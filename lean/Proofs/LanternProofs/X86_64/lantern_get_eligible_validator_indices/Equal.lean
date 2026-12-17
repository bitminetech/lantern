import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.GetEligibleValidatorIndices
import LanternModels.X86_64.lantern_get_eligible_validator_indicesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetEligibleValidatorIndices Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_get_eligible_validator_indices.bytes0
  | .minimal => lantern_get_eligible_validator_indices.bytes1

def lengthOf (_ : Shape) := 126
abbrev stepBound (_ : Memory) (a : Args) : Nat := 50+50*a.count

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 (p : Shape) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
private def i7 : Instr := ⟨.lea .q .rax {index := some .rdx, scale := .s8, disp := addr 24}, 8⟩
private def i15 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
private def i18 : Instr := ⟨.jcc .b 100, 2⟩
private def i20 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 48}), 4⟩
private def i24 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i28 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i31 : Instr := ⟨.jcc .e 4, 2⟩
private def i33 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i37 : Instr := ⟨.lea .q .r10 {base := some .rcx, disp := addr 1}, 4⟩
private def i41 (p : Shape) : Instr := ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdi, disp := addr (valRef p)}), 7⟩
private def i48 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i51 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def i54 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
private def i57 : Instr := ⟨.jcc .ae 46, 2⟩
private def i59 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 104}), 4⟩
private def i63 : Instr := ⟨.jcc .b 6, 2⟩
private def i65 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 112}), 4⟩
private def i69 : Instr := ⟨.jcc .b 12, 2⟩
private def i71 : Instr := ⟨.bin .cmp .b (.mem {base := some .rdi, disp := addr 88}) (.imm 0), 4⟩
private def i75 : Instr := ⟨.jcc .e 15, 2⟩
private def i77 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rdi, disp := addr 120}), 4⟩
private def i81 : Instr := ⟨.jcc .ae 9, 2⟩
private def i83 : Instr := ⟨.mov .q (.mem {base := some .rsi, index := some .r9, scale := .s8, disp := addr 24}) (.reg .r8), 5⟩
private def i88 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
private def i92 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 128), 7⟩
private def i99 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
private def i103 : Instr := ⟨.jmp (.rel (-51)), 2⟩
private def i105 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 8}) (.imm 24), 8⟩
private def i113 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 16}) (.reg .r9), 4⟩
private def i120 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, (i0 p), [0x48, 0x8b, 0x97, 0x30, 0x01, 0x08, 0x00]),
     (7, i7, [0x48, 0x8d, 0x04, 0xd5, 0x18, 0x00, 0x00, 0x00]),
     (15, i15, [0x48, 0x39, 0x06]),
     (18, i18, [0x72, 0x64]),
     (20, i20, [0x48, 0x8b, 0x4f, 0x30]),
     (24, (i24 p), [0x48, 0xc1, 0xe9, 0x05]),
     (28, i28, [0x48, 0x85, 0xc9]),
     (31, i31, [0x74, 0x04]),
     (33, i33, [0x48, 0x83, 0xe9, 0x01]),
     (37, i37, [0x4c, 0x8d, 0x51, 0x01]),
     (41, (i41 p), [0x48, 0x03, 0xbf, 0x28, 0x01, 0x08, 0x00]),
     (48, i48, [0x45, 0x31, 0xc0]),
     (51, i51, [0x45, 0x31, 0xc9]),
     (54, i54, [0x49, 0x39, 0xd0]),
     (57, i57, [0x73, 0x2e]),
     (59, i59, [0x48, 0x3b, 0x4f, 0x68]),
     (63, i63, [0x72, 0x06]),
     (65, i65, [0x48, 0x3b, 0x4f, 0x70]),
     (69, i69, [0x72, 0x0c]),
     (71, i71, [0x80, 0x7f, 0x58, 0x00]),
     (75, i75, [0x74, 0x0f]),
     (77, i77, [0x4c, 0x3b, 0x57, 0x78]),
     (81, i81, [0x73, 0x09]),
     (83, i83, [0x4e, 0x89, 0x44, 0xce, 0x18]),
     (88, i88, [0x49, 0x83, 0xc1, 0x01]),
     (92, i92, [0x48, 0x81, 0xc7, 0x80, 0x00, 0x00, 0x00]),
     (99, i99, [0x49, 0x83, 0xc0, 0x01]),
     (103, i103, [0xeb, 0xcd]),
     (105, i105, [0x48, 0xc7, 0x46, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (113, i113, [0x4c, 0x89, 0x4e, 0x10]),
     (117, zeroStatus, [0x31, 0xc0]),
     (119, returnInstr, [0xc3]),
     (120, i120, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (125, returnInstr, [0xc3])]
  | .minimal =>
    [(0, (i0 p), [0x48, 0x8b, 0x97, 0x30, 0x11, 0x00, 0x00]),
     (7, i7, [0x48, 0x8d, 0x04, 0xd5, 0x18, 0x00, 0x00, 0x00]),
     (15, i15, [0x48, 0x39, 0x06]),
     (18, i18, [0x72, 0x64]),
     (20, i20, [0x48, 0x8b, 0x4f, 0x30]),
     (24, (i24 p), [0x48, 0xc1, 0xe9, 0x03]),
     (28, i28, [0x48, 0x85, 0xc9]),
     (31, i31, [0x74, 0x04]),
     (33, i33, [0x48, 0x83, 0xe9, 0x01]),
     (37, i37, [0x4c, 0x8d, 0x51, 0x01]),
     (41, (i41 p), [0x48, 0x03, 0xbf, 0x28, 0x11, 0x00, 0x00]),
     (48, i48, [0x45, 0x31, 0xc0]),
     (51, i51, [0x45, 0x31, 0xc9]),
     (54, i54, [0x49, 0x39, 0xd0]),
     (57, i57, [0x73, 0x2e]),
     (59, i59, [0x48, 0x3b, 0x4f, 0x68]),
     (63, i63, [0x72, 0x06]),
     (65, i65, [0x48, 0x3b, 0x4f, 0x70]),
     (69, i69, [0x72, 0x0c]),
     (71, i71, [0x80, 0x7f, 0x58, 0x00]),
     (75, i75, [0x74, 0x0f]),
     (77, i77, [0x4c, 0x3b, 0x57, 0x78]),
     (81, i81, [0x73, 0x09]),
     (83, i83, [0x4e, 0x89, 0x44, 0xce, 0x18]),
     (88, i88, [0x49, 0x83, 0xc1, 0x01]),
     (92, i92, [0x48, 0x81, 0xc7, 0x80, 0x00, 0x00, 0x00]),
     (99, i99, [0x49, 0x83, 0xc0, 0x01]),
     (103, i103, [0xeb, 0xcd]),
     (105, i105, [0x48, 0xc7, 0x46, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (113, i113, [0x4c, 0x89, 0x4e, 0x10]),
     (117, zeroStatus, [0x31, 0xc0]),
     (119, returnInstr, [0xc3]),
     (120, i120, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (125, returnInstr, [0xc3])]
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


private theorem i0Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i0 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i0 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s = (s.setReg .q .rax (s.regs.get .rdx * 8 + addr 24)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.regs.get .rdx * 8 + addr 24) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i37Step {s : Cpu} (h : s.ms = none) :
    X86.step i37 s = (s.setReg .q .r10 (s.regs.get .rcx + addr 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i37Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .rcx + addr 1) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i37Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i120Step {s : Cpu} (h : s.ms = none) :
    X86.step i120 s = (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i120Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i120 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i120Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i41Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i41 p) s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p))) s.flags)).setReg .q .rdi (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p))))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i41Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i41 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p)))) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i41Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i88Step {s : Cpu} (h : s.ms = none) :
    X86.step i88 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i88Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (1)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i88Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i92Step {s : Cpu} (h : s.ms = none) :
    X86.step i92 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (128) s.flags)).setReg .q .rdi (s.regs.get .rdi + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i92Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i92 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + (128)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i92Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i99Step {s : Cpu} (h : s.ms = none) :
    X86.step i99 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (1) s.flags)).setReg .q .r8 (s.regs.get .r8 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i99,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i99Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i99 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (1)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i99Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = (s.writeMem .q (s.regs.get .rsi + s.regs.get .r9 * 8 + addr 24) (s.regs.get .r8)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i105Step {s : Cpu} (h : s.ms = none) :
    X86.step i105 s = (s.writeMem .q (s.regs.get .rsi + addr 8) 24).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = (s.writeMem .q (s.regs.get .rsi + addr 16) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i15Step {s : Cpu} (h : s.ms = none) :
    X86.step i15 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi)) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i15Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi)) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i15Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i28Step {s : Cpu} (h : s.ms = none) :
    X86.step i28 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i28Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i28Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i54Step {s : Cpu} (h : s.ms = none) :
    X86.step i54 s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rdx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rdx) s.flags)).flags := by
  rw [hb,i54Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i59Step {s : Cpu} (h : s.ms = none) :
    X86.step i59 s = (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rdi + addr 104)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i59Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rdi + addr 104)) s.flags)).flags := by
  rw [hb,i59Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i65Step {s : Cpu} (h : s.ms = none) :
    X86.step i65 s = (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rdi + addr 112)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i65,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i65Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i65 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rdi + addr 112)) s.flags)).flags := by
  rw [hb,i65Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi + addr 88)) (0) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi + addr 88)) (0) s.flags)).flags := by
  rw [hb,i71Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rdi + addr 120)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i77Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rdi + addr 120)) s.flags)).flags := by
  rw [hb,i77Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump18 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 18 mem) (ht : t = step i18 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 120 else 20) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 20 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (100) = e.base + addr 120 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (100)) = true := by
    rw [jump]
    exact (img.2 ⟨120,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 120 else e.base+addr 20} := by
    rw [ht,i18,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump31 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 31 mem) (ht : t = step i31 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 37 else 33) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 33 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (4) = e.base + addr 37 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (4)) = true := by
    rw [jump]
    exact (img.2 ⟨37,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 37 else e.base+addr 33} := by
    rw [ht,i31,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump57 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 57 mem) (ht : t = step i57 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 105 else 59) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 59 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (46) = e.base + addr 105 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (46)) = true := by
    rw [jump]
    exact (img.2 ⟨105,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 105 else e.base+addr 59} := by
    rw [ht,i57,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump63 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 63 mem) (ht : t = step i63 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 71 else 65) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 65 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 71 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact (img.2 ⟨71,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 71 else e.base+addr 65} := by
    rw [ht,i63,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump69 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 69 mem) (ht : t = step i69 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 83 else 71) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 71 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (12) = e.base + addr 83 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact (img.2 ⟨83,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 83 else e.base+addr 71} := by
    rw [ht,i69,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump75 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 75 mem) (ht : t = step i75 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 92 else 77) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 77 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 92 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact (img.2 ⟨92,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 92 else e.base+addr 77} := by
    rw [ht,i75,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump81 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 81 mem) (ht : t = step i81 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 92 else 83) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 83 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 92 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact (img.2 ⟨92,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 92 else e.base+addr 83} := by
    rw [ht,i81,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump103 {e : Env} {s t : Cpu} {a : Args} {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 103 mem)
    (ht : t = step i103 s) : At e t 54 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-51) = e.base + addr 54 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-51)) = true := by
    rw [loc];exact (img.2 ⟨54,by rw [bodySize];unfold lengthOf;decide⟩).1
  rw [ht,i103,step_jmp_rel (-51) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (0) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i51Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i117Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i117Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i24Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i24 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i24
  rw [step_shift_reg_nonzero .shr .q .rcx _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


private theorem i24Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i24 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i24Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g _ _ _ _ _ _ hg _ _ => keep g hg) df fp,set,keep⟩

def doneLog (e : Env) : Log := (e.base+addr 117,zeroStatus) :: (e.base+addr 119,returnInstr) :: []
def badLog (e : Env) : Log := (e.base+addr 120,i120) :: (e.base+addr 125,returnInstr) :: []
def endLog (e : Env) (_a : Args) : Log := (e.base+addr 54,i54) :: (e.base+addr 57,i57) :: (e.base+addr 105,i105) :: (e.base+addr 113,i113) :: doneLog e
def endData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (a.out+8),8⟩ :: ⟨true,addr (a.out+16),8⟩ :: returnData e
def advanceLog (e : Env) (tail : Log) : Log := (e.base+addr 92,i92) :: (e.base+addr 99,i99) :: (e.base+addr 103,i103) :: tail
def putLog (e : Env) (tail : Log) : Log := (e.base+addr 83,i83) :: (e.base+addr 88,i88) :: advanceLog e tail
def putData (a : Args) (i : Nat) (xs : List DataAccess) : List DataAccess :=
  ⟨true,addr (cell a (used a i)),8⟩ :: xs
def withdrawLog (e : Env) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 77,i77) :: (e.base+addr 81,i81) :: (if prev a+1 < withdraw a i then putLog e tail else advanceLog e tail)
def withdrawData (a : Args) (i : Nat) (xs : List DataAccess) : List DataAccess :=
  ⟨false,addr (cursor a i+120),8⟩ :: (if prev a+1 < withdraw a i then putData a i xs else xs)
def flagLog (e : Env) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 71,i71) :: (e.base+addr 75,i75) :: (if slashed a i then withdrawLog e a i tail else advanceLog e tail)
def flagData (a : Args) (i : Nat) (xs : List DataAccess) : List DataAccess :=
  ⟨false,addr (cursor a i+88),1⟩ :: (if slashed a i then withdrawData a i xs else xs)
def exitLog (e : Env) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 65,i65) :: (e.base+addr 69,i69) :: (if prev a < leaveEpoch a i then putLog e tail else flagLog e a i tail)
def exitData (a : Args) (i : Nat) (xs : List DataAccess) : List DataAccess :=
  ⟨false,addr (cursor a i+112),8⟩ :: (if prev a < leaveEpoch a i then putData a i xs else flagData a i xs)
def actLog (e : Env) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 59,i59) :: (e.base+addr 63,i63) :: (if prev a < act a i then flagLog e a i tail else exitLog e a i tail)
def actData (a : Args) (i : Nat) (xs : List DataAccess) : List DataAccess :=
  ⟨false,addr (cursor a i+104),8⟩ :: (if prev a < act a i then flagData a i xs else exitData a i xs)
def loopLog (e : Env) (a : Args) (i : Nat) : Nat → Log
  | 0 => endLog e a
  | n+1 => (e.base+addr 54,i54) :: (e.base+addr 57,i57) :: actLog e a i (loopLog e a (i+1) n)
def loopData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => endData e a
  | n+1 => actData a i (loopData e a (i+1) n)
def initLog (e : Env) (a : Args) : Log := (e.base+addr 37,i37) :: (e.base+addr 41,(i41 (shape a))) :: (e.base+addr 48,i48) :: (e.base+addr 51,i51) :: loopLog e a 0 a.count
def initData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (headAt a),8⟩ :: loopData e a 0 a.count
def trace (e : Env) (a : Args) : Log :=
  (e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,i7) :: (e.base+addr 15,i15) :: (e.base+addr 18,i18) :: (if a.room < need a then badLog e else
    (e.base+addr 20,i20) :: (e.base+addr 24,(i24 (shape a))) :: (e.base+addr 28,i28) :: (e.base+addr 31,i31) :: (if current a = 0 then initLog e a else (e.base+addr 33,i33) :: initLog e a))
def accesses (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (headAt a+8),8⟩ :: ⟨false,addr a.out,8⟩ ::
    (if a.room < need a then returnData e else ⟨false,addr (a.state+48),8⟩ :: initData e a)

private structure Loop (a : Args) (i : Nat) (s : Cpu) : Prop where
  dst : s.regs.get .rsi = addr a.out
  count : s.regs.get .rdx = addr a.count
  epoch : s.regs.get .rcx = addr (prev a)
  cur : s.regs.get .rdi = addr (cursor a i)
  idx : s.regs.get .r8 = addr i
  len : s.regs.get .r9 = addr (used a i)
  nx : s.regs.get .r10 = addr (prev a+1)


private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a (i+1) mem.read)
    (s92 : Cpu) (H92 : At e s92 92 mem) (dst : s92.regs.get .rsi = addr a.out)
    (count : s92.regs.get .rdx = addr a.count) (epoch : s92.regs.get .rcx = addr (prev a))
    (cur : s92.regs.get .rdi = addr (cursor a i)) (idx : s92.regs.get .r8 = addr i)
    (len : s92.regs.get .r9 = addr (used a (i+1))) (nx : s92.regs.get .r10 = addr (prev a+1))  :
    Runs e m a s92 (advanceLog e tail) (xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s99,eq92⟩ : ∃ t, t = step i92 s92 := ⟨_,rfl⟩
  obtain ⟨H99,set92,keep92⟩ := i92Write H92 eq92
  obtain ⟨s103,eq99⟩ : ∃ t, t = step i99 s99 := ⟨_,rfl⟩
  obtain ⟨H103,set99,keep99⟩ := i99Write H99 eq99
  obtain ⟨s105,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H105,regs103⟩ := jump103 img H103 eq103
  have cur : s105.regs.get .rdi = addr (cursor a (i+1)) := by
    rw [regs103,keep99 _ (by decide),set92,cur,show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have idx : s105.regs.get .r8 = addr (i+1) := by
    rw [regs103,set99,keep92 _ (by decide),idx];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := cont mem img h _ H105 ⟨by rw [regs103,keep99 .rsi (by decide),keep92 .rsi (by decide),dst],by rw [regs103,keep99 .rdx (by decide),keep92 .rdx (by decide),count],by rw [regs103,keep99 .rcx (by decide),keep92 .rcx (by decide),epoch],cur,idx,by rw [regs103,keep99 .r9 (by decide),keep92 .r9 (by decide),len],by rw [regs103,keep99 .r10 (by decide),keep92 .r10 (by decide),nx]⟩
  have run103 := prepend ha H103 (by rw [H103.memory];exact img) (op := i103) (by cases shape a <;> decide) (by cases shape a <;> decide) eq103 rfl rfl rfl (items := []) rfl rest
  have run99 := prepend ha H99 (by rw [H99.memory];exact img) (op := i99) (by cases shape a <;> decide) (by cases shape a <;> decide) eq99 rfl rfl rfl (items := []) rfl run103
  have run92 := prepend ha H92 (by rw [H92.memory];exact img) (op := i92) (by cases shape a <;> decide) (by cases shape a <;> decide) eq92 rfl rfl rfl (items := []) rfl run99
  exact run92

private theorem pushIndex {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s83 : Cpu) (H83 : At e s83 83 mem) (l : Loop a i s83) (yes : selected a i = true) :
    Runs e m a s83 (putLog e tail) (putData a i xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s88,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  have loc83 : s83.regs.get .rsi + s83.regs.get .r9 * 8 + addr 24 = addr (cell a (used a i)) := by
    rw [l.dst,l.len,show cell a (used a i) = a.out+used a i*8+24 by unfold cell;omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  have obs83 : accessOf i83 s83 = [⟨true,addr (cell a (used a i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    <;> simpa [addr] using loc83
  have regs83 : s88.regs = s83.regs := by rw [eq83,i83Step H83.live];rfl
  have H88 : At e s88 88 s88.mem := by
    rw [eq83,i83Step H83.live]
    exact ⟨H83.live,by rw [Cpu.setRip_rip,H83.pc,BitVec.add_assoc];rfl,rfl,H83.regs,H83.direction,H83.fp⟩
  have mem83 : s88.mem = mem.writeSize .q (addr (cell a (used a i))) (addr i) := by
    rw [eq83,i83Step H83.live,loc83,l.idx,← H83.memory] <;> rfl
  obtain ⟨img88,w83⟩ := write ha img (cell a (used a i)) i (by unfold Fits cell;omega)
    (by omega) (fun _ hq => writableCell cap hi yes hq)
  rw [← mem83] at img88 w83
  obtain ⟨s92,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H92,set88,keep88⟩ := i88Write H88 eq88
  have len : s92.regs.get .r9 = addr (used a (i+1)) := by
    rw [set88,regs83,l.len,usedNext yes];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := advance he ha cap hi cont img88 (h.push he cap hi yes w83) _ H92 (by rw [keep88 .rsi (by decide),regs83,l.dst]) (by rw [keep88 .rdx (by decide),regs83,l.count]) (by rw [keep88 .rcx (by decide),regs83,l.epoch]) (by rw [keep88 .rdi (by decide),regs83,l.cur]) (by rw [keep88 .r8 (by decide),regs83,l.idx]) len (by rw [keep88 .r10 (by decide),regs83,l.nx])
  have run88 := prepend ha H88 img88 (op := i88) (by cases shape a <;> decide) (by cases shape a <;> decide) eq88 rfl rfl rfl (items := []) rfl rest
  have run83 := prepend ha H83 (by rw [H83.memory];exact img) (op := i83) (by cases shape a <;> decide) (by cases shape a <;> decide) eq83 rfl rfl rfl obs83 run88
  exact run83

private theorem skipIndexStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s92 : Cpu) (H92 : At e s92 92 mem) (l : Loop a i s92) (no : selected a i = false) :
    Runs e m a s92 (advanceLog e tail) (xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  exact advance he ha cap hi cont img (h.skip no) _ H92 l.dst l.count l.epoch l.cur l.idx
    (by rw [usedSame no];exact l.len) l.nx

private theorem byteZero (m : Mem) (p : Nat) (flags : Flags) :
    Cc.eval .e (Flags.sub .b (m.readSize .b (addr p)) 0 flags) =
      decide (u8At m.read p = 0) := by
  have read : m.readSize .b (addr p) = (m.read (addr p)).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  rw [read]
  change _ = decide ((m.read (addr p)).toNat = 0)
  suffices ∀ v : BitVec 8, Cc.eval .e (Flags.sub .b (v.setWidth 64) 0 flags) = decide (v.toNat = 0) from this _
  intro v
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc]
  <;> (revert v;decide +kernel)


private theorem withdrawStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s77 : Cpu) (H77 : At e s77 77 mem) (l : Loop a i s77) (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) (sl : slashed a i = true) :
    Runs e m a s77 (withdrawLog e a i tail) (withdrawData a i xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s81,eq77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  obtain ⟨H81,regs77,flags77⟩ := i77Write H77 eq77
  have loc77 : s77.regs.get .rdi + addr 120 = addr (cursor a i+120) := by rw [l.cur,← BitVec.ofNat_add]
  have obs77 : accessOf i77 s77 = [⟨false,addr (cursor a i+120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset] <;> simpa [addr] using loc77
  have val : s77.mem.readSize .q (s77.regs.get .rdi + addr 120) = addr (withdraw a i) := by
    rw [loc77,H77.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      (h.fields he cap hi).2.2.1]
  have be := EpochBounds a
  obtain ⟨s83,eq81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  have test : Cc.eval .ae s81.flags = decide (¬(prev a+1 < withdraw a i)) := by
    rw [flags77]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,val,l.nx,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show prev a+1 < 2^64 by omega),Nat.mod_eq_of_lt (show withdraw a i < 2^64 from UInt64.toNat_lt _),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H83,regs81⟩ := jump81 ha img H81 eq81 _ test
  simp only [ite_not] at H83
  have rest : Runs e m a s83 (if prev a+1 < withdraw a i then putLog e tail else advanceLog e tail) (if prev a+1 < withdraw a i then putData a i xs else xs) := by
    by_cases lt : prev a+1 < withdraw a i
    · simp only [ite_eq_left lt] at H83 ⊢
      exact pushIndex he ha cap hi cont img h _ H83 ⟨by rw [regs81,regs77,l.dst],by rw [regs81,regs77,l.count],by rw [regs81,regs77,l.epoch],by rw [regs81,regs77,l.cur],by rw [regs81,regs77,l.idx],by rw [regs81,regs77,l.len],by rw [regs81,regs77,l.nx]⟩ (by simp [selected,sl,lt])
    · simp only [ite_eq_right lt] at H83 ⊢
      exact skipIndexStep he ha cap hi cont img h _ H83 ⟨by rw [regs81,regs77,l.dst],by rw [regs81,regs77,l.count],by rw [regs81,regs77,l.epoch],by rw [regs81,regs77,l.cur],by rw [regs81,regs77,l.idx],by rw [regs81,regs77,l.len],by rw [regs81,regs77,l.nx]⟩ (by simp [selected,lt];omega)
  have run81 := prepend ha H81 (by rw [H81.memory];exact img) (op := i81) (by cases shape a <;> decide) (by cases shape a <;> decide) eq81 rfl rfl rfl (items := []) rfl rest
  have run77 := prepend ha H77 (by rw [H77.memory];exact img) (op := i77) (by cases shape a <;> decide) (by cases shape a <;> decide) eq77 rfl rfl rfl obs77 run81
  exact run77

private theorem flagStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s71 : Cpu) (H71 : At e s71 71 mem) (l : Loop a i s71) (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) :
    Runs e m a s71 (flagLog e a i tail) (flagData a i xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s75,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,regs71,flags71⟩ := i71Write H71 eq71
  have loc71 : s71.regs.get .rdi + addr 88 = addr (cursor a i+88) := by rw [l.cur,← BitVec.ofNat_add]
  have obs71 : accessOf i71 s71 = [⟨false,addr (cursor a i+88),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset] <;> simpa [addr] using loc71
  obtain ⟨s77,eq75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
  have test : Cc.eval .e s75.flags = decide (¬slashed a i = true) := by
    rw [flags71]
    change Cc.eval .e (Flags.sub .b _ 0 _) = _
    rw [loc71,H71.memory,byteZero]
    simp [← (h.fields he cap hi).2.2.2]
  obtain ⟨H77,regs75⟩ := jump75 ha img H75 eq75 _ test
  simp only [ite_not] at H77
  have rest : Runs e m a s77 (if slashed a i = true then withdrawLog e a i tail else advanceLog e tail) (if slashed a i = true then withdrawData a i xs else xs) := by
    by_cases lt : slashed a i = true
    · simp only [ite_eq_left lt] at H77 ⊢
      exact withdrawStep he ha cap hi cont img h _ H77 ⟨by rw [regs75,regs71,l.dst],by rw [regs75,regs71,l.count],by rw [regs75,regs71,l.epoch],by rw [regs75,regs71,l.cur],by rw [regs75,regs71,l.idx],by rw [regs75,regs71,l.len],by rw [regs75,regs71,l.nx]⟩ off lt
    · simp only [ite_eq_right lt] at H77 ⊢
      exact skipIndexStep he ha cap hi cont img h _ H77 ⟨by rw [regs75,regs71,l.dst],by rw [regs75,regs71,l.count],by rw [regs75,regs71,l.epoch],by rw [regs75,regs71,l.cur],by rw [regs75,regs71,l.idx],by rw [regs75,regs71,l.len],by rw [regs75,regs71,l.nx]⟩ (by simp [selected,lt];omega)
  have run75 := prepend ha H75 (by rw [H75.memory];exact img) (op := i75) (by cases shape a <;> decide) (by cases shape a <;> decide) eq75 rfl rfl rfl (items := []) rfl rest
  have run71 := prepend ha H71 (by rw [H71.memory];exact img) (op := i71) (by cases shape a <;> decide) (by cases shape a <;> decide) eq71 rfl rfl rfl obs71 run75
  exact run71

private theorem exitStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s65 : Cpu) (H65 : At e s65 65 mem) (l : Loop a i s65) (lo : act a i ≤ prev a) :
    Runs e m a s65 (exitLog e a i tail) (exitData a i xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s69,eq65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  obtain ⟨H69,regs65,flags65⟩ := i65Write H65 eq65
  have loc65 : s65.regs.get .rdi + addr 112 = addr (cursor a i+112) := by rw [l.cur,← BitVec.ofNat_add]
  have obs65 : accessOf i65 s65 = [⟨false,addr (cursor a i+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i65,Ea.addr,Ea.offset] <;> simpa [addr] using loc65
  have val : s65.mem.readSize .q (s65.regs.get .rdi + addr 112) = addr (leaveEpoch a i) := by
    rw [loc65,H65.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      (h.fields he cap hi).2.1]
  have be := EpochBounds a
  obtain ⟨s71,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  have test : Cc.eval .b s69.flags = decide ((prev a < leaveEpoch a i)) := by
    rw [flags65]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,val,l.epoch,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show prev a < 2^64 by omega),Nat.mod_eq_of_lt (show leaveEpoch a i < 2^64 from UInt64.toNat_lt _),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H71,regs69⟩ := jump69 ha img H69 eq69 _ test
  have rest : Runs e m a s71 (if prev a < leaveEpoch a i then putLog e tail else flagLog e a i tail) (if prev a < leaveEpoch a i then putData a i xs else flagData a i xs) := by
    by_cases lt : prev a < leaveEpoch a i
    · simp only [ite_eq_left lt] at H71 ⊢
      exact pushIndex he ha cap hi cont img h _ H71 ⟨by rw [regs69,regs65,l.dst],by rw [regs69,regs65,l.count],by rw [regs69,regs65,l.epoch],by rw [regs69,regs65,l.cur],by rw [regs69,regs65,l.idx],by rw [regs69,regs65,l.len],by rw [regs69,regs65,l.nx]⟩ (by simp [selected,lo,lt])
    · simp only [ite_eq_right lt] at H71 ⊢
      exact flagStep he ha cap hi cont img h _ H71 ⟨by rw [regs69,regs65,l.dst],by rw [regs69,regs65,l.count],by rw [regs69,regs65,l.epoch],by rw [regs69,regs65,l.cur],by rw [regs69,regs65,l.idx],by rw [regs69,regs65,l.len],by rw [regs69,regs65,l.nx]⟩ (by omega)
  have run69 := prepend ha H69 (by rw [H69.memory];exact img) (op := i69) (by cases shape a <;> decide) (by cases shape a <;> decide) eq69 rfl rfl rfl (items := []) rfl rest
  have run65 := prepend ha H65 (by rw [H65.memory];exact img) (op := i65) (by cases shape a <;> decide) (by cases shape a <;> decide) eq65 rfl rfl rfl obs65 run69
  exact run65

private theorem actStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 54 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s59 : Cpu) (H59 : At e s59 59 mem) (l : Loop a i s59)  :
    Runs e m a s59 (actLog e a i tail) (actData a i xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have hu := usedBound a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s63,eq59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  obtain ⟨H63,regs59,flags59⟩ := i59Write H59 eq59
  have loc59 : s59.regs.get .rdi + addr 104 = addr (cursor a i+104) := by rw [l.cur,← BitVec.ofNat_add]
  have obs59 : accessOf i59 s59 = [⟨false,addr (cursor a i+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset] <;> simpa [addr] using loc59
  have val : s59.mem.readSize .q (s59.regs.get .rdi + addr 104) = addr (act a i) := by
    rw [loc59,H59.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      (h.fields he cap hi).1]
  have be := EpochBounds a
  obtain ⟨s65,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  have test : Cc.eval .b s63.flags = decide ((prev a < act a i)) := by
    rw [flags59]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,val,l.epoch,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show prev a < 2^64 by omega),Nat.mod_eq_of_lt (show act a i < 2^64 from UInt64.toNat_lt _),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H65,regs63⟩ := jump63 ha img H63 eq63 _ test
  have rest : Runs e m a s65 (if prev a < act a i then flagLog e a i tail else exitLog e a i tail) (if prev a < act a i then flagData a i xs else exitData a i xs) := by
    by_cases lt : prev a < act a i
    · simp only [ite_eq_left lt] at H65 ⊢
      exact flagStep he ha cap hi cont img h _ H65 ⟨by rw [regs63,regs59,l.dst],by rw [regs63,regs59,l.count],by rw [regs63,regs59,l.epoch],by rw [regs63,regs59,l.cur],by rw [regs63,regs59,l.idx],by rw [regs63,regs59,l.len],by rw [regs63,regs59,l.nx]⟩ (by omega)
    · simp only [ite_eq_right lt] at H65 ⊢
      exact exitStep he ha cap hi cont img h _ H65 ⟨by rw [regs63,regs59,l.dst],by rw [regs63,regs59,l.count],by rw [regs63,regs59,l.epoch],by rw [regs63,regs59,l.cur],by rw [regs63,regs59,l.idx],by rw [regs63,regs59,l.len],by rw [regs63,regs59,l.nx]⟩ (by omega)
  have run63 := prepend ha H63 (by rw [H63.memory];exact img) (op := i63) (by cases shape a <;> decide) (by cases shape a <;> decide) eq63 rfl rfl rfl (items := []) rfl rest
  have run59 := prepend ha H59 (by rw [H59.memory];exact img) (op := i59) (by cases shape a <;> decide) (by cases shape a <;> decide) eq59 rfl rfl rfl obs59 run63
  exact run59

private theorem publishList {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a a.count mem.read) (s105 : Cpu) (H105 : At e s105 105 mem)
    (l : Loop a a.count s105) :
    Runs e m a s105 ((e.base+addr 105,i105) :: (e.base+addr 113,i113) :: doneLog e) (endData e a) := by
  have hb := he.bounds
  have hu := usedBound a a.count
  have hn := he.num
  have room : 24+8*a.count ≤ a.room := cap
  have img105 : bytesLoaded (imageBytes (shape a)) e.base s105.mem := (by rw [H105.memory];exact img)
  obtain ⟨s113,eq105⟩ : ∃ t, t = step i105 s105 := ⟨_,rfl⟩
  have loc105 : s105.regs.get .rsi + addr (8) = addr (a.out+8) := by rw [l.dst,← BitVec.ofNat_add]
  have obs105 : accessOf i105 s105 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i105,Ea.addr,Ea.offset] <;> simpa [addr] using loc105
  have regs105 : s113.regs = s105.regs := by rw [eq105,i105Step H105.live];rfl
  have H113 : At e s113 113 s113.mem := by
    rw [eq105,i105Step H105.live]
    exact ⟨H105.live,by rw [Cpu.setRip_rip,H105.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H105.regs,H105.direction,H105.fp⟩
  have mem105 : s113.mem = s105.mem.writeSize .q (addr (a.out+8)) (addr (24)) := by
    rw [eq105,i105Step H105.live,loc105] <;> rfl
  obtain ⟨img113,w105⟩ := write ha img105 (a.out+8) (24) (by unfold Fits;omega)
    (by decide) (by intro q hq;refine ⟨cap,?_⟩;unfold Within at *;omega)
  rw [← mem105] at img113 w105
  obtain ⟨s117,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  have loc113 : s113.regs.get .rsi + addr (16) = addr (a.out+16) := by rw [regs105,l.dst,← BitVec.ofNat_add]
  have obs113 : accessOf i113 s113 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset] <;> simpa [addr] using loc113
  have val113 : s113.regs.get .r9 = addr (used a a.count) := by rw [regs105,l.len]
  have regs113 : s117.regs = s113.regs := by rw [eq113,i113Step H113.live];rfl
  have H117 : At e s117 117 s117.mem := by
    rw [eq113,i113Step H113.live]
    exact ⟨H113.live,by rw [Cpu.setRip_rip,H113.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H113.regs,H113.direction,H113.fp⟩
  have mem113 : s117.mem = s113.mem.writeSize .q (addr (a.out+16)) (addr (used a a.count)) := by
    rw [eq113,i113Step H113.live,loc113,val113] <;> rfl
  obtain ⟨img117,w113⟩ := write ha img113 (a.out+16) (used a a.count) (by unfold Fits;omega)
    (by omega) (by intro q hq;refine ⟨cap,?_⟩;unfold Within at *;omega)
  rw [← mem113] at img117 w113
  obtain ⟨s119,eq117⟩ : ∃ t, t = step zeroStatus s117 := ⟨_,rfl⟩
  obtain ⟨H119,set117,keep117⟩ := i117Write H117 eq117
  rw [H105.memory] at w105
  have rest := done he ha 119 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H119 img117 (by rw [set117];exact h.finish he cap w105 w113)
  have run117 := prepend ha H117 img117 (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq117 rfl rfl rfl (items := []) rfl rest
  have run113 := prepend ha H113 img113 (op := i113) (by cases shape a <;> decide) (by cases shape a <;> decide) eq113 rfl rfl rfl obs113 run117
  have run105 := prepend ha H105 img105 (op := i105) (by cases shape a <;> decide) (by cases shape a <;> decide) eq105 rfl rfl rfl obs105 run113
  exact run105

private theorem scanLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read) (s54 : Cpu) (H54 : At e s54 54 mem) (l : Loop a i s54) :
    Runs e m a s54 (loopLog e a i n) (loopData e a i n) := by
  induction n generalizing i mem s54 with
  | zero =>
    have hn := he.num
    obtain ⟨s57,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
    obtain ⟨H57,regs54,flags54⟩ := i54Write H54 eq54
    obtain ⟨s59,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
    have test : Cc.eval .ae s57.flags = decide (¬(i < a.count)) := by
      rw [flags54]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (hn),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H59,regs57⟩ := jump57 ha img H57 eq57 _ test
    simp only [ite_not] at H59
    rw [ite_eq_right (by omega)] at H59
    have eq : i = a.count := by omega
    subst i
    have rest := publishList he ha cap img h _ H59 ⟨by rw [regs57,regs54,l.dst],by rw [regs57,regs54,l.count],by rw [regs57,regs54,l.epoch],by rw [regs57,regs54,l.cur],by rw [regs57,regs54,l.idx],by rw [regs57,regs54,l.len],by rw [regs57,regs54,l.nx]⟩
    have run57 := prepend ha H57 (by rw [H57.memory];exact img) (op := i57) (by cases shape a <;> decide) (by cases shape a <;> decide) eq57 rfl rfl rfl (items := []) rfl rest
    have run54 := prepend ha H54 (by rw [H54.memory];exact img) (op := i54) (by cases shape a <;> decide) (by cases shape a <;> decide) eq54 rfl rfl rfl (items := []) rfl run57
    exact run54
  | succ n ih =>
    have hn := he.num
    obtain ⟨s57,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
    obtain ⟨H57,regs54,flags54⟩ := i54Write H54 eq54
    obtain ⟨s59,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
    have test : Cc.eval .ae s57.flags = decide (¬(i < a.count)) := by
      rw [flags54]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (hn),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H59,regs57⟩ := jump57 ha img H57 eq57 _ test
    simp only [ite_not] at H59
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H59
    have rest := actStep he ha cap hi (ih (i+1) (by omega)) img h _ H59 ⟨by rw [regs57,regs54,l.dst],by rw [regs57,regs54,l.count],by rw [regs57,regs54,l.epoch],by rw [regs57,regs54,l.cur],by rw [regs57,regs54,l.idx],by rw [regs57,regs54,l.len],by rw [regs57,regs54,l.nx]⟩
    have run57 := prepend ha H57 (by rw [H57.memory];exact img) (op := i57) (by cases shape a <;> decide) (by cases shape a <;> decide) eq57 rfl rfl rfl (items := []) rfl rest
    have run54 := prepend ha H54 (by rw [H54.memory];exact img) (op := i54) (by cases shape a <;> decide) (by cases shape a <;> decide) eq54 rfl rfl rfl (items := []) rfl run57
    exact run54

private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) (s37 : Cpu) (H37 : At e s37 37 e.cpu.mem)
    (state : s37.regs.get .rdi = addr a.state) (dst : s37.regs.get .rsi = addr a.out)
    (count : s37.regs.get .rdx = addr a.count) (epoch : s37.regs.get .rcx = addr (prev a)) :
    Runs e m a s37 (initLog e a) (initData e a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  obtain ⟨s41,eq37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  obtain ⟨H41,set37,keep37⟩ := i37Write H37 eq37
  obtain ⟨s48,eq41⟩ : ∃ t, t = step (i41 (shape a)) s41 := ⟨_,rfl⟩
  obtain ⟨H48,set41,keep41⟩ := i41Write (shape a) H41 eq41
  obtain ⟨s51,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H51,set48,keep48⟩ := i48Write H48 eq48
  obtain ⟨s54,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H54,set51,keep51⟩ := i51Write H51 eq51
  have loc41 : s41.regs.get .rdi + addr (valRef (shape a)) = addr (headAt a) := by
    rw [keep37 _ (by decide),state,← BitVec.ofNat_add];rfl
  have obs41 : accessOf (i41 (shape a)) s41 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i41,Ea.addr,Ea.offset] <;> simpa [addr] using loc41
  have cur : s48.regs.get .rdi = addr (cursor a 0) := by
    rw [set41,loc41,H41.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),
      he.offsetEq,keep37 _ (by decide),state,← BitVec.ofNat_add];rfl
  have nx : s41.regs.get .r10 = addr (prev a+1) := by
    rw [set37,epoch];unfold addr;rw [BitVec.ofNat_add]
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  have h : Scanned m a 0 e.cpu.mem.read := by rw [show e.cpu.mem.read = m from funext ha.2.memory];exact start ..

  have rest := scanLoop he ha cap a.count 0 (by omega) _ init h _ H54 ⟨by rw [keep51 .rsi (by decide),keep48 .rsi (by decide),keep41 .rsi (by decide),keep37 .rsi (by decide),dst],by rw [keep51 .rdx (by decide),keep48 .rdx (by decide),keep41 .rdx (by decide),keep37 .rdx (by decide),count],by rw [keep51 .rcx (by decide),keep48 .rcx (by decide),keep41 .rcx (by decide),keep37 .rcx (by decide),epoch],by rw [keep51 .rdi (by decide),keep48 .rdi (by decide),cur],by rw [keep51 .r8 (by decide),set48] <;> rfl,by rw [set51];rfl,by rw [keep51 .r10 (by decide),keep48 .r10 (by decide),keep41 .r10 (by decide),nx]⟩
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by cases shape a <;> decide) (by cases shape a <;> decide) eq51 rfl rfl rfl (items := []) rfl rest
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) (by cases shape a <;> decide) (by cases shape a <;> decide) eq48 rfl rfl rfl (items := []) rfl run51
  have run41 := prepend ha H41 (loaded ha H41) (op := (i41 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq41 rfl rfl rfl obs41 run48
  have run37 := prepend ha H37 (loaded ha H37) (op := i37) (by cases shape a <;> decide) (by cases shape a <;> decide) eq37 rfl rfl rfl (items := []) rfl run41
  exact run37

private theorem setup {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (cap : need a ≤ a.room) (s20 : Cpu) (H20 : At e s20 20 e.cpu.mem)
    (state : s20.regs.get .rdi = addr a.state) (dst : s20.regs.get .rsi = addr a.out)
    (count : s20.regs.get .rdx = addr a.count) :
    Runs e m a s20 ((e.base+addr 20,i20) :: (e.base+addr 24,(i24 (shape a))) :: (e.base+addr 28,i28) :: (e.base+addr 31,i31) :: (if current a = 0 then initLog e a else (e.base+addr 33,i33) :: initLog e a))
      (⟨false,addr (a.state+48),8⟩ :: initData e a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  obtain ⟨s24,eq20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H24,set20,keep20⟩ := i20Write H20 eq20
  obtain ⟨s28,eq24⟩ : ∃ t, t = step (i24 (shape a)) s24 := ⟨_,rfl⟩
  obtain ⟨H28,set24,keep24⟩ := i24Write (shape a) H24 eq24
  obtain ⟨s31,eq28⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  obtain ⟨H31,regs28,flags28⟩ := i28Write H28 eq28
  obtain ⟨s33,eq31⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have loc20 : s20.regs.get .rdi + addr 48 = addr (a.state+48) := by rw [state,← BitVec.ofNat_add]
  have obs20 : accessOf i20 s20 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset] <;> simpa [addr] using loc20
  have epoch : s28.regs.get .rcx = addr (current a) := by
    rw [set24,set20,loc20,H20.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.slotEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.slot.toNat_lt,
      Nat.mod_eq_of_lt (EpochBounds a).1];rfl
  have test : Cc.eval .e s31.flags = decide (current a = 0) := by
    rw [flags28]
    have zero : addr (current a) = 0 ↔ current a = 0 := natEq _ 0 (EpochBounds a).1 (by decide)
    simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,epoch,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact zero
  obtain ⟨H33,regs31⟩ := jump31 ha (by rw [← ha.1.loaded];exact ha.2.loaded) H31 eq31 _ test
  have rest : Runs e m a s33 (if current a = 0 then initLog e a else (e.base+addr 33,i33) :: initLog e a) (initData e a) := by
    by_cases hz : current a = 0
    · simp only [ite_eq_left hz] at H33 ⊢
      exact prepare he ha cap _ H33 (by rw [regs31,regs28,keep24 .rdi (by decide),keep20 .rdi (by decide),state]) (by rw [regs31,regs28,keep24 .rsi (by decide),keep20 .rsi (by decide),dst]) (by rw [regs31,regs28,keep24 .rdx (by decide),keep20 .rdx (by decide),count])
        (by rw [regs31,regs28,epoch];unfold prev;rw [hz])
    · simp only [ite_eq_right hz] at H33 ⊢
      obtain ⟨s37,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
      obtain ⟨H37,set33,keep33⟩ := i33Write H33 eq33
      have prevEq : s37.regs.get .rcx = addr (prev a) := by
        rw [set33,regs31,regs28,epoch,show current a = prev a+1 by unfold prev;omega]
        unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
      have rest := prepare he ha cap _ H37 (by rw [keep33 .rdi (by decide),regs31,regs28,keep24 .rdi (by decide),keep20 .rdi (by decide),state]) (by rw [keep33 .rsi (by decide),regs31,regs28,keep24 .rsi (by decide),keep20 .rsi (by decide),dst]) (by rw [keep33 .rdx (by decide),regs31,regs28,keep24 .rdx (by decide),keep20 .rdx (by decide),count]) prevEq
      have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by cases shape a <;> decide) (by cases shape a <;> decide) eq33 rfl rfl rfl (items := []) rfl rest
      exact run33
  have run31 := prepend ha H31 (loaded ha H31) (op := i31) (by cases shape a <;> decide) (by cases shape a <;> decide) eq31 rfl rfl rfl (items := []) rfl rest
  have run28 := prepend ha H28 (loaded ha H28) (op := i28) (by cases shape a <;> decide) (by cases shape a <;> decide) eq28 rfl rfl rfl (items := []) rfl run31
  have run24 := prepend ha H24 (loaded ha H24) (op := (i24 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq24 rfl rfl rfl (items := []) rfl run28
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) (by cases shape a <;> decide) (by cases shape a <;> decide) eq20 rfl rfl rfl obs20 run24
  exact run20
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds

  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  obtain ⟨s7,eq0⟩ : ∃ t, t = step (i0 (shape a)) s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write (shape a) H0 eq0
  obtain ⟨s15,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H15,set7,keep7⟩ := i7Write H7 eq7
  obtain ⟨s18,eq15⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
  obtain ⟨H18,regs15,flags15⟩ := i15Write H15 eq15
  have loc0 : s0.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by
    rw [state,← BitVec.ofNat_add];unfold headAt;rw [Nat.add_assoc]
  have obs0 : accessOf (i0 (shape a)) s0 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have num : s7.regs.get .rdx = addr a.count := by
    rw [set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have val : s15.regs.get .rax = addr (need a) := by
    rw [set7,num];unfold addr need;rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm,BitVec.mul_comm];rfl
  have loc15 : s15.regs.get .rsi = addr a.out := by rw [keep7 .rsi (by decide),keep0 .rsi (by decide),body]
  have obs15 : accessOf i15 s15 = [⟨false,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i15,Ea.addr,Ea.offset] <;> simpa [addr] using loc15
  have room : s15.mem.readSize .q (s15.regs.get .rsi) = addr a.room := by
    rw [loc15,H15.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.sizeEq]
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s20,eq18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  have test : Cc.eval .b s18.flags = decide ((a.room < need a)) := by
    rw [flags15]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,room,val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (show need a < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H20,regs18⟩ := jump18 ha init H18 eq18 _ test
  have rest : Runs e m a s20 (if a.room < need a then badLog e else (e.base+addr 20,i20) :: (e.base+addr 24,(i24 (shape a))) :: (e.base+addr 28,i28) :: (e.base+addr 31,i31) :: (if current a = 0 then initLog e a else (e.base+addr 33,i33) :: initLog e a))
      (if a.room < need a then returnData e else ⟨false,addr (a.state+48),8⟩ :: initData e a) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H20 ⊢
      let s120 := s20
      have H120 : At e s120 120 e.cpu.mem := H20
      obtain ⟨s125,eq120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
      obtain ⟨H125,set120,keep120⟩ := i120Write H120 eq120
      have rest := done he ha 125 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H125 init (by rw [set120,show e.cpu.mem.read = m from funext ha.2.memory];exact short m bad)
      have run120 := prepend ha H120 (loaded ha H120) (op := i120) (by cases shape a <;> decide) (by cases shape a <;> decide) eq120 rfl rfl rfl (items := []) rfl rest
      exact run120
    · simp only [ite_eq_right bad] at H20 ⊢
      exact setup he ha (by omega) _ H20 (by rw [regs18,regs15,keep7 .rdi (by decide),keep0 .rdi (by decide),state]) (by rw [regs18,regs15,loc15]) (by rw [regs18,regs15,keep7 .rdx (by decide),num])
  have run18 := prepend ha H18 (loaded ha H18) (op := i18) (by cases shape a <;> decide) (by cases shape a <;> decide) eq18 rfl rfl rfl (items := []) rfl rest
  have run15 := prepend ha H15 (loaded ha H15) (op := i15) (by cases shape a <;> decide) (by cases shape a <;> decide) eq15 rfl rfl rfl obs15 run18
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by cases shape a <;> decide) (by cases shape a <;> decide) eq7 rfl rfl rfl (items := []) rfl run15
  have run0 := prepend ha H0 (loaded ha H0) (op := (i0 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run7
  exact run0

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have ret : Allowed e a (returnData e) := by
    intro x hx
    exact .inl (List.mem_singleton.mp hx)
  have read (p n : Nat) (lo : a.state ≤ p) (up : p+n ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,n⟩ :=
    .inr (.inl ⟨p,n,by unfold Fits;omega,by intro q hq;left;unfold Within at *;omega,rfl⟩)
  have loop (cap : need a ≤ a.room) (n i : Nat) (ct : i+n = a.count) :
      Allowed e a (loopData e a i n) := by
    have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
    induction n generalizing i with
    | zero =>
      apply Allowed.add
      · apply ret.add
        exact .inr (.inr ⟨a.out+16,8,by unfold Fits;omega,
          by intro q hq;refine ⟨cap,?_⟩;unfold Within at *;omega,rfl⟩)
      · exact .inr (.inr ⟨a.out+8,8,by unfold Fits;omega,
          by intro q hq;refine ⟨cap,?_⟩;unfold Within at *;omega,rfl⟩)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have hu := usedBound a i
      let xs := loopData e a (i+1) n
      have tail := ih (i+1) (by omega)
      have put (yes : selected a i = true) : Allowed e a (putData a i xs) := by
        apply tail.add
        exact .inr (.inr ⟨cell a (used a i),8,by unfold Fits cell;omega,
          fun _ hq => writableCell cap hi yes hq,rfl⟩)
      have flag : Allowed e a (flagData a i xs) := by
        unfold flagData
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · next sl =>
          unfold withdrawData
          refine Allowed.add ?_ (read _ _ (by omega) (by omega))
          split
          · next lt => exact put (by simp [selected,lt,sl])
          · exact tail
        · exact tail
      rw [loopData]
      unfold actData
      refine Allowed.add ?_ (read _ _ (by omega) (by omega))
      split
      · exact flag
      · next lo =>
        unfold exitData
        refine Allowed.add ?_ (read _ _ (by omega) (by omega))
        split
        · next lt => exact put (by simp [selected,lt,Nat.le_of_not_gt lo])
        · exact flag
  unfold accesses
  refine Allowed.add ?_ (read _ _ (by omega) (by omega))
  refine Allowed.add ?_ (.inr (.inl ⟨a.out,8,by unfold Fits;omega,fun _ h => .inr h,rfl⟩))
  split
  · exact ret
  · exact ((loop (by omega) a.count 0 (by omega)).add (read _ _ (by omega) (by omega))).add
      (read _ _ (by omega) (by omega))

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
  have loop (n i : Nat) : (loopLog e a i n).length ≤ 6+40*n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have := ih (i+1)
      simp only [loopLog,actLog,exitLog,flagLog,withdrawLog,putLog,advanceLog,List.length_cons]
      (repeat' split) <;> simp only [List.length_cons] <;> omega
  constructor
  · have := loop a.count 0
    simp only [trace,badLog,initLog,List.length_cons,stepBound]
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
    | zero => simp only [loopLog,endLog,doneLog,loopData,endData,returnData,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ n ih =>
      rw [loopLog,loopLog,loopData,loopData,(ih (i+1)).1,(ih (i+1)).2]
      simp only [actLog,exitLog,flagLog,withdrawLog,putLog,advanceLog,hp.1,and_self]
  simp only [trace,badLog,initLog,accesses,initData,returnData,(loop a.count 0).1,(loop a.count 0).2,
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

abbrev ControlTrace : Prop := Lantern.Reference.GetEligibleValidatorIndices.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,.capella,0x20000,0x30000,0x8000,24,0x4000,0,#[]⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write 0x30000 24).write 0x30008 24).write 0x21129 64
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 126 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw : Within 0x30008 16 p := w.2;unfold Within at hw;omega
    · intro p hp
      have hw : Within 0x30008 16 p := hp.2
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 126 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices

namespace Lantern.X86_64.lantern_get_eligible_validator_indices

abbrev machine := Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.stepBound

theorem equal : Lantern.Reference.GetEligibleValidatorIndices.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.equal

theorem publicTrace : Lantern.Reference.GetEligibleValidatorIndices.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetEligibleValidatorIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_eligible_validator_indices.controlTrace

end Lantern.X86_64.lantern_get_eligible_validator_indices
