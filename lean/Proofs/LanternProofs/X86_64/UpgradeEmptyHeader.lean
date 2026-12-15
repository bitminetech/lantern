import LanternReference.UpgradeEmptyHeader
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternModels.X86_64.lantern_upgrade_empty_headerImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.UpgradeEmptyHeader

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeEmptyHeader Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9000000


abbrev imageBytes := lantern_upgrade_empty_header.bytes0


abbrev stepBound (_ : Memory) (_ : Args) : Nat := 74

set_option maxRecDepth 12000

private def sizeReg : Instr := ⟨.mov .d (.reg .rcx) (.imm 560),5⟩
private def clearReg : Instr := ⟨.mov .d (.reg .rdx) (.imm 0),5⟩
private def source (n : Nat) : GPR := if n = 0 ∨ n = 56 then .rcx else .rdx
private def width (n : Nat) := if n = 0 then 3 else if n < 16 then 4 else 7
private def pos (n : Nat) := if n = 0 then 10 else if n < 16 then 9+4*n else 73+7*(n-16)
private def writeWord (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rdi,disp := addr (n*8)}) (.reg (source n)),width n⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, sizeReg, [0xb9, 0x30, 0x02, 0x00, 0x00]),
   (5, clearReg, [0xba, 0x00, 0x00, 0x00, 0x00]),
   (10, writeWord 0, [0x48, 0x89, 0x0f]),
   (13, writeWord 1, [0x48, 0x89, 0x57, 0x08]),
   (17, writeWord 2, [0x48, 0x89, 0x57, 0x10]),
   (21, writeWord 3, [0x48, 0x89, 0x57, 0x18]),
   (25, writeWord 4, [0x48, 0x89, 0x57, 0x20]),
   (29, writeWord 5, [0x48, 0x89, 0x57, 0x28]),
   (33, writeWord 6, [0x48, 0x89, 0x57, 0x30]),
   (37, writeWord 7, [0x48, 0x89, 0x57, 0x38]),
   (41, writeWord 8, [0x48, 0x89, 0x57, 0x40]),
   (45, writeWord 9, [0x48, 0x89, 0x57, 0x48]),
   (49, writeWord 10, [0x48, 0x89, 0x57, 0x50]),
   (53, writeWord 11, [0x48, 0x89, 0x57, 0x58]),
   (57, writeWord 12, [0x48, 0x89, 0x57, 0x60]),
   (61, writeWord 13, [0x48, 0x89, 0x57, 0x68]),
   (65, writeWord 14, [0x48, 0x89, 0x57, 0x70]),
   (69, writeWord 15, [0x48, 0x89, 0x57, 0x78]),
   (73, writeWord 16, [0x48, 0x89, 0x97, 0x80, 0x00, 0x00, 0x00]),
   (80, writeWord 17, [0x48, 0x89, 0x97, 0x88, 0x00, 0x00, 0x00]),
   (87, writeWord 18, [0x48, 0x89, 0x97, 0x90, 0x00, 0x00, 0x00]),
   (94, writeWord 19, [0x48, 0x89, 0x97, 0x98, 0x00, 0x00, 0x00]),
   (101, writeWord 20, [0x48, 0x89, 0x97, 0xa0, 0x00, 0x00, 0x00]),
   (108, writeWord 21, [0x48, 0x89, 0x97, 0xa8, 0x00, 0x00, 0x00]),
   (115, writeWord 22, [0x48, 0x89, 0x97, 0xb0, 0x00, 0x00, 0x00]),
   (122, writeWord 23, [0x48, 0x89, 0x97, 0xb8, 0x00, 0x00, 0x00]),
   (129, writeWord 24, [0x48, 0x89, 0x97, 0xc0, 0x00, 0x00, 0x00]),
   (136, writeWord 25, [0x48, 0x89, 0x97, 0xc8, 0x00, 0x00, 0x00]),
   (143, writeWord 26, [0x48, 0x89, 0x97, 0xd0, 0x00, 0x00, 0x00]),
   (150, writeWord 27, [0x48, 0x89, 0x97, 0xd8, 0x00, 0x00, 0x00]),
   (157, writeWord 28, [0x48, 0x89, 0x97, 0xe0, 0x00, 0x00, 0x00]),
   (164, writeWord 29, [0x48, 0x89, 0x97, 0xe8, 0x00, 0x00, 0x00]),
   (171, writeWord 30, [0x48, 0x89, 0x97, 0xf0, 0x00, 0x00, 0x00]),
   (178, writeWord 31, [0x48, 0x89, 0x97, 0xf8, 0x00, 0x00, 0x00]),
   (185, writeWord 32, [0x48, 0x89, 0x97, 0x00, 0x01, 0x00, 0x00]),
   (192, writeWord 33, [0x48, 0x89, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (199, writeWord 34, [0x48, 0x89, 0x97, 0x10, 0x01, 0x00, 0x00]),
   (206, writeWord 35, [0x48, 0x89, 0x97, 0x18, 0x01, 0x00, 0x00]),
   (213, writeWord 36, [0x48, 0x89, 0x97, 0x20, 0x01, 0x00, 0x00]),
   (220, writeWord 37, [0x48, 0x89, 0x97, 0x28, 0x01, 0x00, 0x00]),
   (227, writeWord 38, [0x48, 0x89, 0x97, 0x30, 0x01, 0x00, 0x00]),
   (234, writeWord 39, [0x48, 0x89, 0x97, 0x38, 0x01, 0x00, 0x00]),
   (241, writeWord 40, [0x48, 0x89, 0x97, 0x40, 0x01, 0x00, 0x00]),
   (248, writeWord 41, [0x48, 0x89, 0x97, 0x48, 0x01, 0x00, 0x00]),
   (255, writeWord 42, [0x48, 0x89, 0x97, 0x50, 0x01, 0x00, 0x00]),
   (262, writeWord 43, [0x48, 0x89, 0x97, 0x58, 0x01, 0x00, 0x00]),
   (269, writeWord 44, [0x48, 0x89, 0x97, 0x60, 0x01, 0x00, 0x00]),
   (276, writeWord 45, [0x48, 0x89, 0x97, 0x68, 0x01, 0x00, 0x00]),
   (283, writeWord 46, [0x48, 0x89, 0x97, 0x70, 0x01, 0x00, 0x00]),
   (290, writeWord 47, [0x48, 0x89, 0x97, 0x78, 0x01, 0x00, 0x00]),
   (297, writeWord 48, [0x48, 0x89, 0x97, 0x80, 0x01, 0x00, 0x00]),
   (304, writeWord 49, [0x48, 0x89, 0x97, 0x88, 0x01, 0x00, 0x00]),
   (311, writeWord 50, [0x48, 0x89, 0x97, 0x90, 0x01, 0x00, 0x00]),
   (318, writeWord 51, [0x48, 0x89, 0x97, 0x98, 0x01, 0x00, 0x00]),
   (325, writeWord 52, [0x48, 0x89, 0x97, 0xa0, 0x01, 0x00, 0x00]),
   (332, writeWord 53, [0x48, 0x89, 0x97, 0xa8, 0x01, 0x00, 0x00]),
   (339, writeWord 54, [0x48, 0x89, 0x97, 0xb0, 0x01, 0x00, 0x00]),
   (346, writeWord 55, [0x48, 0x89, 0x97, 0xb8, 0x01, 0x00, 0x00]),
   (353, writeWord 56, [0x48, 0x89, 0x8f, 0xc0, 0x01, 0x00, 0x00]),
   (360, writeWord 57, [0x48, 0x89, 0x97, 0xc8, 0x01, 0x00, 0x00]),
   (367, writeWord 58, [0x48, 0x89, 0x97, 0xd0, 0x01, 0x00, 0x00]),
   (374, writeWord 59, [0x48, 0x89, 0x97, 0xd8, 0x01, 0x00, 0x00]),
   (381, writeWord 60, [0x48, 0x89, 0x97, 0xe0, 0x01, 0x00, 0x00]),
   (388, writeWord 61, [0x48, 0x89, 0x97, 0xe8, 0x01, 0x00, 0x00]),
   (395, writeWord 62, [0x48, 0x89, 0x97, 0xf0, 0x01, 0x00, 0x00]),
   (402, writeWord 63, [0x48, 0x89, 0x97, 0xf8, 0x01, 0x00, 0x00]),
   (409, writeWord 64, [0x48, 0x89, 0x97, 0x00, 0x02, 0x00, 0x00]),
   (416, writeWord 65, [0x48, 0x89, 0x97, 0x08, 0x02, 0x00, 0x00]),
   (423, writeWord 66, [0x48, 0x89, 0x97, 0x10, 0x02, 0x00, 0x00]),
   (430, writeWord 67, [0x48, 0x89, 0x97, 0x18, 0x02, 0x00, 0x00]),
   (437, writeWord 68, [0x48, 0x89, 0x97, 0x20, 0x02, 0x00, 0x00]),
   (444, writeWord 69, [0x48, 0x89, 0x97, 0x28, 0x02, 0x00, 0x00]),
   (451, zeroStatus, [0x31, 0xc0]),
   (453, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 454 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ (spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬spec.writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded imageBytes e.base mem := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 454) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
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


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 454)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (zero : s.regs.get .rax = 0)
    (ok : result m a Status.OK mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem fetchWrite (i : Fin 70) : instrAt (pos i.val) = some (writeWord i.val) := by
  decide +revert

private theorem forward (i : Fin 70) :
    pos i.val + width i.val = pos (i.val+1) ∧ pos (i.val+1) ≤ 454 := by decide +revert

private def path (base : Val) : Nat → Nat → Log
  | _, 0 => [(base+addr 451,zeroStatus),(base+addr 453,returnInstr)]
  | n, k+1 => (base+addr (pos n),writeWord n)::path base (n+1) k

private def items (a : Args) (sp : Val) : Nat → Nat → List DataAccess
  | _, 0 => [⟨false,sp,8⟩]
  | n, k+1 => ⟨true,addr (dst a+n*8),8⟩ :: items a sp (n+1) k

def trace (e : Env) : Log :=
  (e.base+addr 0,sizeReg)::(e.base+addr 5,clearReg)::path e.base 0 70

def accesses (e : Env) (a : Args) := items a (e.cpu.regs.get .rsp) 0 70

private theorem writeStep {s : Cpu} (h : s.ms = none) (n : Nat) :
    step (writeWord n) s = (s.writeMem .q (s.regs.get .rdi + addr (n*8))
      (s.regs.get (source n))).setRip (s.rip + addr (width n)) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl

private structure Ready (e : Env) (m : Memory) (a : Args) (n : Nat) (s : Cpu) : Prop where
  cpu : At e s (pos n) s.mem
  size : s.regs.get .rcx = addr 560
  zero : s.regs.get .rdx = addr 0
  copied : Copied m a n s.mem.read

private theorem wordStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n : Nat) (hn : n < 70) {s : Cpu} (h : Ready e m a n s) (tr : Log) (acc : List DataAccess)
    (next : ∀ u, Ready e m a (n+1) u → Runs e m a u tr acc) :
    Runs e m a s ((e.base+addr (pos n),writeWord n)::tr)
      (⟨true,addr (dst a+n*8),8⟩::acc) := by
  obtain ⟨u,hu⟩ : ∃ u, u = step (writeWord n) s := ⟨_,rfl⟩
  have ptr : s.regs.get .rdi = addr (dst a) :=
    (h.cpu.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have dstAddr : s.regs.get .rdi + addr (n*8) = addr (dst a+n*8) := by
    rw [ptr,← BitVec.ofNat_add]
  let val := addr (field n)
  have value : s.regs.get (source n) = val := by
    unfold source val field
    split
    · exact h.size
    · exact h.zero
  have limit : n*8+8 ≤ 560 := by omega
  have post : u.mem = s.mem.writeSize .q (addr (dst a+n*8)) val := by
    rw [hu,writeStep h.cpu.live]
    change s.mem.writeSize .q _ _ = _
    rw [dstAddr,value]
  obtain ⟨move,fit⟩ := forward ⟨n,hn⟩
  change pos n + width n = pos (n+1) at move
  have last : Ready e m a (n+1) u := by
    constructor
    · rw [hu,writeStep h.cpu.live]
      refine ⟨h.cpu.live,?_,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩
      change s.rip + addr (width n) = _
      rw [h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add,move]
    · rw [hu,writeStep h.cpu.live];exact h.size
    · rw [hu,writeStep h.cpu.live];exact h.zero
    · rw [post]
      apply h.copied.next he hn
      · exact ⟨field_lt n,(readLE_write8 s.mem _ val (he.wordFits limit)).trans
          (Nat.mod_eq_of_lt (field_lt n))⟩
      · exact writeSize_q_unchanged s.mem _ val (he.wordFits limit)
  have enc := fetchWrite ⟨n,hn⟩
  change instrAt (pos n) = some (writeWord n) at enc
  refine prepend ha h.cpu (loaded ha h.copied.frame) enc
    (show pos n+width n ≤ 454 from move.symm ▸ fit) hu rfl rfl rfl
    (items := [⟨true,addr (dst a+n*8),8⟩]) ?_ (next u last)
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,dstAddr]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ (machine).returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬spec.writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  have hi := ha.1
  have hadm := ha.2
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have series (k n : Nat) (total : n+k = 70) (s : Cpu) (h : Ready e m a n s) :
      Runs e m a s (path e.base n k) (items a (e.cpu.regs.get .rsp) n k) := by
    induction k generalizing n s with
    | zero =>
      have : n = 70 := by omega
      subst n
      obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus s := ⟨_,rfl⟩
      obtain ⟨B,z⟩ := zeroed h.cpu hb
      have tail := done ha 453 rfl (by decide) b B z h.copied.finish
      exact prepend ha h.cpu (loaded ha h.copied.frame) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail
    | succ k ih =>
      exact wordStep he ha n (by omega) h _ _ (ih (n+1) (by omega))
  obtain ⟨b,hb⟩ : ∃ b, b = step sizeReg e.cpu := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step clearReg b := ⟨_,rfl⟩
  have first : b = (e.cpu.setReg .q .rcx 560).setRip (e.cpu.rip+5) := by
    rw [hb,sizeReg,step_mov_reg_imm .d .rcx _ init.live];rfl
  have B : At e b 5 e.cpu.mem := by
    rw [first]
    refine init.same (len := 5) init.live rfl rfl ?_ rfl rfl
    intro g _ ne _ _
    cases g <;> first | rfl | exact (ne rfl).elim
  have second : c = (b.setReg .q .rdx 0).setRip (b.rip+5) := by
    rw [hc,clearReg,step_mov_reg_imm .d .rdx _ B.live];rfl
  have C : At e c 10 e.cpu.mem := by
    rw [second]
    refine B.same (len := 5) B.live rfl rfl ?_ rfl rfl
    intro g _ _ ne _
    cases g <;> first | rfl | exact (ne rfl).elim
  have ready : Ready e m a 0 c := by
    refine ⟨?_,?_,?_,?_⟩
    · exact ⟨C.live,C.pc,rfl,C.regs,C.direction,C.fp⟩
    · rw [second,first];rfl
    · rw [second];rfl
    · rw [C.memory];exact initial a hadm.memory
  have tail := series 70 0 rfl c ready
  have after := prepend ha B (B.memory.symm ▸ hcode) rfl (by decide) hc rfl rfl rfl (items := []) rfl tail
  have run := prepend ha init hcode rfl (by decide) hb rfl rfl rfl (items := []) rfl after
  obtain ⟨f,walk,closed,status,abi,⟨res,frame⟩,obs⟩ := run
  exact ⟨f,walk,closed,status,abi,res,frame,obs⟩

private theorem memItems (a : Args) (sp : Val) (n k : Nat) (total : n+k = 70)
    (x : DataAccess) (hx : x ∈ items a sp n k) :
    x = ⟨false,sp,8⟩ ∨ ∃ j, j < 70 ∧ x = ⟨true,addr (dst a+j*8),8⟩ := by
  induction k generalizing n with
  | zero => exact Or.inl (List.mem_singleton.mp hx)
  | succ k ih =>
    rw [items,List.mem_cons] at hx
    exact hx.elim (fun eq => Or.inr ⟨n,by omega,eq⟩) (ih (n+1) (by omega))

private theorem accessInside {p n off : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < 8 := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases memItems a (e.cpu.regs.get .rsp) 0 70 rfl x hraw with rfl | ⟨i,lt,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    exact accessInside (off := i*8) (w := true) he.outFits (by omega) hp

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : spec.Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, hs, habi, hres, hframe, hacc, hc, hsp⟩ := execution e m a he ha
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hs).elim
            noFailedEffects := fun hn => (hn hs).elim
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl _ }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, rfl⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.UpgradeEmptyHeader.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (Regs.set default .rdi (addr args.header)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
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
      rcases hi with rfl; decide
    · intro i hi
      have h : i = 0 := by change i < 1 at hi;omega
      subst i
      rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · exact fun h => h
      · change ¬Within 0x20038 560 p; unfold Within; omega
    · intro p hp
      change Within 0x20038 560 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.UpgradeEmptyHeader
