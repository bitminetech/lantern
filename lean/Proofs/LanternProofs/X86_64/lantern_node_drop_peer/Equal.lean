import LanternReference.NodeDropPeer
import LanternModels.X86_64.lantern_node_drop_peerImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_drop_peer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDropPeer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args)  := 69

abbrev imageBytes := lantern_node_drop_peer.bytes0
private abbrev bodyLen := 351

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private def scale (d : GPR) : Instr := ⟨.imulr .q d (.reg .rax) (some (addr 240)),7⟩
private abbrev plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rdx),3⟩
private abbrev before (v : Val) : Instr := ⟨.lea .q .rax {base := some .r9,disp := v},4⟩
private abbrev prev : Instr := before 0xffffffffffffffff#64
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .r9 .rsi 0 3, [0x4c, 0x8b, 0x0e]),
   (3, prev, [0x49, 0x8d, 0x41, 0xff]),
   (7, scale .r10, [0x4c, 0x69, 0xd0, 0xf0, 0x00, 0x00, 0x00]),
   (14, plus .r10, [0x49, 0x01, 0xd2]),
   (17, readWord .r8 .rdi 0 3, [0x4c, 0x8b, 0x07]),
   (20, plus .r8, [0x49, 0x01, 0xd0]),
   (23, writeWord .rax .rsi 0 3, [0x48, 0x89, 0x06]),
   (26, readWord .rax .r10 0 3, [0x49, 0x8b, 0x02]),
   (29, writeWord .rax .r8 0 3, [0x49, 0x89, 0x00]),
   (32, readWord .rax .r10 8 4, [0x49, 0x8b, 0x42, 0x08]),
   (36, writeWord .rax .r8 8 4, [0x49, 0x89, 0x40, 0x08]),
   (40, readWord .rax .r10 16 4, [0x49, 0x8b, 0x42, 0x10]),
   (44, writeWord .rax .r8 16 4, [0x49, 0x89, 0x40, 0x10]),
   (48, readWord .rax .r10 24 4, [0x49, 0x8b, 0x42, 0x18]),
   (52, writeWord .rax .r8 24 4, [0x49, 0x89, 0x40, 0x18]),
   (56, readWord .rax .r10 32 4, [0x49, 0x8b, 0x42, 0x20]),
   (60, writeWord .rax .r8 32 4, [0x49, 0x89, 0x40, 0x20]),
   (64, readWord .rax .r10 40 4, [0x49, 0x8b, 0x42, 0x28]),
   (68, writeWord .rax .r8 40 4, [0x49, 0x89, 0x40, 0x28]),
   (72, readWord .rax .r10 48 4, [0x49, 0x8b, 0x42, 0x30]),
   (76, writeWord .rax .r8 48 4, [0x49, 0x89, 0x40, 0x30]),
   (80, readWord .rax .r10 56 4, [0x49, 0x8b, 0x42, 0x38]),
   (84, writeWord .rax .r8 56 4, [0x49, 0x89, 0x40, 0x38]),
   (88, readWord .rax .r10 64 4, [0x49, 0x8b, 0x42, 0x40]),
   (92, writeWord .rax .r8 64 4, [0x49, 0x89, 0x40, 0x40]),
   (96, readWord .rax .r10 72 4, [0x49, 0x8b, 0x42, 0x48]),
   (100, writeWord .rax .r8 72 4, [0x49, 0x89, 0x40, 0x48]),
   (104, readWord .rax .r10 80 4, [0x49, 0x8b, 0x42, 0x50]),
   (108, writeWord .rax .r8 80 4, [0x49, 0x89, 0x40, 0x50]),
   (112, readWord .rax .r10 88 4, [0x49, 0x8b, 0x42, 0x58]),
   (116, writeWord .rax .r8 88 4, [0x49, 0x89, 0x40, 0x58]),
   (120, readWord .rax .r10 96 4, [0x49, 0x8b, 0x42, 0x60]),
   (124, writeWord .rax .r8 96 4, [0x49, 0x89, 0x40, 0x60]),
   (128, readWord .rax .r10 104 4, [0x49, 0x8b, 0x42, 0x68]),
   (132, writeWord .rax .r8 104 4, [0x49, 0x89, 0x40, 0x68]),
   (136, readWord .rax .r10 112 4, [0x49, 0x8b, 0x42, 0x70]),
   (140, writeWord .rax .r8 112 4, [0x49, 0x89, 0x40, 0x70]),
   (144, readWord .rax .r10 120 4, [0x49, 0x8b, 0x42, 0x78]),
   (148, writeWord .rax .r8 120 4, [0x49, 0x89, 0x40, 0x78]),
   (152, readWord .rax .r10 128 7, [0x49, 0x8b, 0x82, 0x80, 0x00, 0x00, 0x00]),
   (159, writeWord .rax .r8 128 7, [0x49, 0x89, 0x80, 0x80, 0x00, 0x00, 0x00]),
   (166, readWord .rax .r10 136 7, [0x49, 0x8b, 0x82, 0x88, 0x00, 0x00, 0x00]),
   (173, writeWord .rax .r8 136 7, [0x49, 0x89, 0x80, 0x88, 0x00, 0x00, 0x00]),
   (180, readWord .rax .r10 144 7, [0x49, 0x8b, 0x82, 0x90, 0x00, 0x00, 0x00]),
   (187, writeWord .rax .r8 144 7, [0x49, 0x89, 0x80, 0x90, 0x00, 0x00, 0x00]),
   (194, readWord .rax .r10 152 7, [0x49, 0x8b, 0x82, 0x98, 0x00, 0x00, 0x00]),
   (201, writeWord .rax .r8 152 7, [0x49, 0x89, 0x80, 0x98, 0x00, 0x00, 0x00]),
   (208, readWord .rax .r10 160 7, [0x49, 0x8b, 0x82, 0xa0, 0x00, 0x00, 0x00]),
   (215, writeWord .rax .r8 160 7, [0x49, 0x89, 0x80, 0xa0, 0x00, 0x00, 0x00]),
   (222, readWord .rax .r10 168 7, [0x49, 0x8b, 0x82, 0xa8, 0x00, 0x00, 0x00]),
   (229, writeWord .rax .r8 168 7, [0x49, 0x89, 0x80, 0xa8, 0x00, 0x00, 0x00]),
   (236, readWord .rax .r10 176 7, [0x49, 0x8b, 0x82, 0xb0, 0x00, 0x00, 0x00]),
   (243, writeWord .rax .r8 176 7, [0x49, 0x89, 0x80, 0xb0, 0x00, 0x00, 0x00]),
   (250, readWord .rax .r10 184 7, [0x49, 0x8b, 0x82, 0xb8, 0x00, 0x00, 0x00]),
   (257, writeWord .rax .r8 184 7, [0x49, 0x89, 0x80, 0xb8, 0x00, 0x00, 0x00]),
   (264, readWord .rax .r10 192 7, [0x49, 0x8b, 0x82, 0xc0, 0x00, 0x00, 0x00]),
   (271, writeWord .rax .r8 192 7, [0x49, 0x89, 0x80, 0xc0, 0x00, 0x00, 0x00]),
   (278, readWord .rax .r10 200 7, [0x49, 0x8b, 0x82, 0xc8, 0x00, 0x00, 0x00]),
   (285, writeWord .rax .r8 200 7, [0x49, 0x89, 0x80, 0xc8, 0x00, 0x00, 0x00]),
   (292, readWord .rax .r10 208 7, [0x49, 0x8b, 0x82, 0xd0, 0x00, 0x00, 0x00]),
   (299, writeWord .rax .r8 208 7, [0x49, 0x89, 0x80, 0xd0, 0x00, 0x00, 0x00]),
   (306, readWord .rax .r10 216 7, [0x49, 0x8b, 0x82, 0xd8, 0x00, 0x00, 0x00]),
   (313, writeWord .rax .r8 216 7, [0x49, 0x89, 0x80, 0xd8, 0x00, 0x00, 0x00]),
   (320, readWord .rax .r10 224 7, [0x49, 0x8b, 0x82, 0xe0, 0x00, 0x00, 0x00]),
   (327, writeWord .rax .r8 224 7, [0x49, 0x89, 0x80, 0xe0, 0x00, 0x00, 0x00]),
   (334, readWord .rax .r10 232 7, [0x49, 0x8b, 0x82, 0xe8, 0x00, 0x00, 0x00]),
   (341, writeWord .rax .r8 232 7, [0x49, 0x89, 0x80, 0xe8, 0x00, 0x00, 0x00]),
   (348, zeroStatus, [0x31, 0xc0]),
   (350, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by
  decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = bodyLen := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes)) ((instrAt)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec).readable m a) ((spec).writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → (g ≠ .r8 ∧ g ≠ .r10) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → (g ≠ .r8 ∧ g ≠ .r10) → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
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
    (h : Image e) (hl : bytesLoaded ((imageBytes)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt)) off = some i)
    (fits : off + i.len ≤ ((imageBytes)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes)) ((instrAt)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; simp [bodyLen] at fits <;> omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes) e.base mem := by
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide : (imageBytes).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes) e.base s.mem)
    {op : Instr} (found : (instrAt) i = some op)
    (fits : i + op.len ≤ (bodyLen)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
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
    (i : Nat) (op : (instrAt) i = some returnInstr) (bound : i+1 ≤ (bodyLen))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ (g ≠ .r8 ∧ g ≠ .r10) := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl



private theorem writeStep {s : Cpu} (h : s.ms = none) (r base : GPR) (d len : Nat) :
    step (writeWord r base d len) s =
      (s.writeMem .q (s.regs.get base + addr d) (s.regs.get r)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

variable {e : Env} {m : Memory} {a : Args}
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

private theorem mulr10 {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (scale .r10) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = s.regs.get .rax * addr 240 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,scale,step_imulr .q .r10 _ (some (addr 240)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | exact (hg rfl).elim | rfl

private theorem step2 (s : Cpu) (h : Live s) (d : GPR) :
    step (plus d) s = next {put s d (s.regs.get d + s.regs.get .rdx) with flags := Flags.add .q (s.regs.get d) (s.regs.get .rdx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step6 (s : Cpu) (h : Live s) (v : Val) :
    step (before v) s = next (put s .rax (s.regs.get .r9 + v)) 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem prevStep {s t : Cpu} {mem : Mem} (h : At e s 3 mem) (v : Val)
    (eq : t = step (before v) s) :
    At e t 7 mem ∧ t.regs.get .rax = s.regs.get .r9 + v ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  rw [eq,step6 _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _
    exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)
  · intro g hg;exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)

private theorem addAddr (a : Args) (j : Nat) :
    addr j * addr 240 + addr a.rows = addr (row a j) := by
  unfold row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]


private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.count,8⟩,
   ⟨false,addr a.index,8⟩,
   ⟨true,addr a.count,8⟩,
   ⟨false,addr (src a 0),8⟩,
   ⟨true,addr (cell a 1),8⟩,
   ⟨false,addr (src a 1),8⟩,
   ⟨true,addr (cell a 2),8⟩,
   ⟨false,addr (src a 2),8⟩,
   ⟨true,addr (cell a 3),8⟩,
   ⟨false,addr (src a 3),8⟩,
   ⟨true,addr (cell a 4),8⟩,
   ⟨false,addr (src a 4),8⟩,
   ⟨true,addr (cell a 5),8⟩,
   ⟨false,addr (src a 5),8⟩,
   ⟨true,addr (cell a 6),8⟩,
   ⟨false,addr (src a 6),8⟩,
   ⟨true,addr (cell a 7),8⟩,
   ⟨false,addr (src a 7),8⟩,
   ⟨true,addr (cell a 8),8⟩,
   ⟨false,addr (src a 8),8⟩,
   ⟨true,addr (cell a 9),8⟩,
   ⟨false,addr (src a 9),8⟩,
   ⟨true,addr (cell a 10),8⟩,
   ⟨false,addr (src a 10),8⟩,
   ⟨true,addr (cell a 11),8⟩,
   ⟨false,addr (src a 11),8⟩,
   ⟨true,addr (cell a 12),8⟩,
   ⟨false,addr (src a 12),8⟩,
   ⟨true,addr (cell a 13),8⟩,
   ⟨false,addr (src a 13),8⟩,
   ⟨true,addr (cell a 14),8⟩,
   ⟨false,addr (src a 14),8⟩,
   ⟨true,addr (cell a 15),8⟩,
   ⟨false,addr (src a 15),8⟩,
   ⟨true,addr (cell a 16),8⟩,
   ⟨false,addr (src a 16),8⟩,
   ⟨true,addr (cell a 17),8⟩,
   ⟨false,addr (src a 17),8⟩,
   ⟨true,addr (cell a 18),8⟩,
   ⟨false,addr (src a 18),8⟩,
   ⟨true,addr (cell a 19),8⟩,
   ⟨false,addr (src a 19),8⟩,
   ⟨true,addr (cell a 20),8⟩,
   ⟨false,addr (src a 20),8⟩,
   ⟨true,addr (cell a 21),8⟩,
   ⟨false,addr (src a 21),8⟩,
   ⟨true,addr (cell a 22),8⟩,
   ⟨false,addr (src a 22),8⟩,
   ⟨true,addr (cell a 23),8⟩,
   ⟨false,addr (src a 23),8⟩,
   ⟨true,addr (cell a 24),8⟩,
   ⟨false,addr (src a 24),8⟩,
   ⟨true,addr (cell a 25),8⟩,
   ⟨false,addr (src a 25),8⟩,
   ⟨true,addr (cell a 26),8⟩,
   ⟨false,addr (src a 26),8⟩,
   ⟨true,addr (cell a 27),8⟩,
   ⟨false,addr (src a 27),8⟩,
   ⟨true,addr (cell a 28),8⟩,
   ⟨false,addr (src a 28),8⟩,
   ⟨true,addr (cell a 29),8⟩,
   ⟨false,addr (src a 29),8⟩,
   ⟨true,addr (cell a 30),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem copyWord (ha : admitted e m a) (he : Entry m a) {s : Cpu} {i : Nat}
    (h : At e s i s.mem) (j : Nat) (hj : j < 30) (d : Nat) (hi : i+d+d ≤ bodyLen)
    (ld : instrAt i = some (readWord .rax .r10 (j*8) d))
    (st : instrAt (i+d) = some (writeWord .rax .r8 (j*8) d))
    (fromRow : s.regs.get .r10 = addr (row a (a.len-1))) (toRow : s.regs.get .r8 = addr (row a a.pos))
    (filled : Filled m a (j+1) s.mem.read) (log : Log) (acc : List DataAccess)
    (nextStep : ∀ t : Cpu, At e t (i+d+d) t.mem → t.regs.get .r10 = addr (row a (a.len-1)) →
      t.regs.get .r8 = addr (row a a.pos) → Filled m a (j+2) t.mem.read → Runs e m a t log acc) :
    Runs e m a s ((e.base+addr i,readWord .rax .r10 (j*8) d)::
      (e.base+addr (i+d),writeWord .rax .r8 (j*8) d)::log)
      (⟨false,addr (src a j),8⟩ :: ⟨true,addr (cell a (j+1)),8⟩ :: acc) := by
  obtain ⟨t,st1⟩ : ∃ b, b = step (readWord .rax .r10 (j*8) d) s := ⟨_,rfl⟩
  have ht : At e t (i+d) s.mem := by
    rw [st1,readStep h.live]
    refine h.same (len := d) h.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr : s.regs.get .r10 + addr (j*8) = addr (src a j) := by
    rw [fromRow,← BitVec.ofNat_add];rfl
  have v : t.regs.get .rax = addr (value m a (j+1)) := by
    rw [st1,readStep h.live,Cpu.setRip_regs,setReg_q_same,ptr,
      readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) (he.srcFit hj),filled.pending j hj (by omega)];rfl
  have dest : t.regs.get .r8 + addr (j*8) = addr (cell a (j+1)) := by
    have h8 : t.regs.get .r8 = addr (row a a.pos) := by rw [st1,readStep h.live];exact toRow
    rw [h8,← BitVec.ofNat_add];rfl
  obtain ⟨u,st2⟩ : ∃ b, b = step (writeWord .rax .r8 (j*8) d) t := ⟨_,rfl⟩
  have hu : At e u (i+d+d) u.mem := by
    rw [st2,writeStep ht.live]
    refine ⟨ht.live,?_,rfl,ht.regs,ht.direction,ht.fp⟩
    change t.rip + addr d = _
    rw [ht.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have fu : Filled m a (j+2) u.mem.read := by
    rw [st2,writeStep ht.live]
    change Filled _ _ _ (t.mem.writeSize .q _ _).read
    rw [ht.memory,dest,v]
    have hf := he.wordFit (by omega : j+1 < 31)
    exact filled.next he (by omega)
      ⟨valueLt he _,(readLE_write8 s.mem _ _ hf).trans (Nat.mod_eq_of_lt (valueLt he _))⟩
      (writeSize_q_unchanged s.mem _ _ hf)
  refine prepend ha h (loaded ha filled.frame) ld (show i+d ≤ bodyLen by omega) st1
    rfl rfl rfl (items := [⟨false,addr (src a j),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr]
  refine prepend ha ht (ht.memory.symm ▸ loaded ha filled.frame) st hi st2
    rfl rfl rfl (items := [⟨true,addr (cell a (j+1)),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,dest]
  refine nextStep u hu ?_ ?_ fu
  · rw [st2,writeStep ht.live,st1,readStep h.live];exact fromRow
  · rw [st2,writeStep ht.live,st1,readStep h.live];exact toRow

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.index := ha.2.argValues 0 (by simp [argsList])


  have count : e.cpu.regs.get .rsi = addr a.count := ha.2.argValues 1 (by simp [argsList])
  have rows : e.cpu.regs.get .rdx = addr a.rows := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .r9 .rsi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr0 : s0.regs.get .rsi = addr a.count :=
    (H0.regs _ (by decide) (by decide) (by decide)).trans count
  have v1 : s1.regs.get .r9 = addr a.len := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,BitVec.add_zero,H0.memory,← he.length]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.countFit
  have obs0 : accessOf (readWord .r9 .rsi 0 3) s0 = [⟨false,addr a.count,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr0]
  obtain ⟨s2,S1⟩ : ∃ b, b = step (prev) s1 := ⟨_,rfl⟩
  obtain ⟨H2,v2,k2⟩ := prevStep H1 0xffffffffffffffff#64 S1
  have len : s2.regs.get .rax = addr (a.len-1) := by
    rw [v2,v1,← he.dec,BitVec.sub_eq_add_neg];rfl
  obtain ⟨s3,S2⟩ : ∃ b, b = step (scale .r10) s2 := ⟨_,rfl⟩
  obtain ⟨H3,v3,k3⟩ := mulr10 H2 S2
  obtain ⟨s4,S3⟩ : ∃ b, b = step (plus .r10) s3 := ⟨_,rfl⟩
  have H4 : At e s4 17 e.cpu.mem := by
    rw [S3,step2 _ H3.live]
    refine H3.same (len := 3) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have v4 : s4.regs.get .r10 = addr (row a (a.len-1)) := by
    rw [S3,step2 _ H3.live]
    change s3.regs.get .r10 + s3.regs.get .rdx = _
    rw [H3.regs .rdx (by decide) (by decide) (by decide),rows,v3,len,addAddr]
  obtain ⟨s5,S4⟩ : ∃ b, b = step (readWord .r8 .rdi 0 3) s4 := ⟨_,rfl⟩
  have H5 : At e s5 20 e.cpu.mem := by
    rw [S4,readStep H4.live]
    refine H4.same (len := 3) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have ptr4 : s4.regs.get .rdi = addr a.index :=
    (H4.regs _ (by decide) (by decide) (by decide)).trans input
  have v5 : s5.regs.get .r8 = addr (a.pos*240) := by
    rw [S4,readStep H4.live,Cpu.setRip_regs,setReg_q_same,ptr4,BitVec.add_zero,H4.memory,← he.selected]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.indexFit
  have obs4 : accessOf (readWord .r8 .rdi 0 3) s4 = [⟨false,addr a.index,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr4]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (plus .r8) s5 := ⟨_,rfl⟩
  have H6 : At e s6 23 e.cpu.mem := by
    rw [S5,step2 _ H5.live]
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have v6 : s6.regs.get .r8 = addr (row a a.pos) := by
    rw [S5,step2 _ H5.live]
    change s5.regs.get .r8 + s5.regs.get .rdx = _
    rw [H5.regs .rdx (by decide) (by decide) (by decide),rows,v5,BitVec.add_comm,← BitVec.ofNat_add];rfl
  have p6 : s6.regs.get .rsi = addr a.count :=
    (H6.regs _ (by decide) (by decide) (by decide)).trans count
  have len6 : s6.regs.get .rax = addr (a.len-1) := by
    rw [S5,step2 _ H5.live,S4,readStep H4.live,S3,step2 _ H3.live]
    exact (k3 _ (by decide)).trans len
  obtain ⟨s7,S6⟩ : ∃ t, t = step (writeWord .rax .rsi 0 3) s6 := ⟨_,rfl⟩
  have H7 : At e s7 26 s7.mem := by
    rw [S6,writeStep H6.live]
    refine ⟨H6.live,?_,rfl,H6.regs,H6.direction,H6.fp⟩
    change s6.rip + addr 3 = _
    rw [H6.pc,BitVec.add_assoc];rfl
  have f6 : Filled m a 0 s6.mem.read := by
    rw [H6.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have f7 : Filled m a 1 s7.mem.read := by
    rw [S6,writeStep H6.live]
    change Filled _ _ _ (s6.mem.writeSize .q _ _).read
    rw [p6,BitVec.add_zero,len6]
    exact f6.next he (by decide)
      ⟨valueLt he 0,(readLE_write8 s6.mem _ _ he.countFit).trans (Nat.mod_eq_of_lt (valueLt he 0))⟩
      (writeSize_q_unchanged s6.mem _ _ he.countFit)
  have obs6 : accessOf (writeWord .rax .rsi 0 3) s6 = [⟨true,addr a.count,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,p6]
  have src7 : s7.regs.get .r10 = addr (row a (a.len-1)) := by
    rw [S6,writeStep H6.live,S5,step2 _ H5.live,S4,readStep H4.live];exact v4
  have dst7 : s7.regs.get .r8 = addr (row a a.pos) := by rw [S6,writeStep H6.live];exact v6
  refine prepend ha H0 bytes (op := readWord .r9 .rsi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.count,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := prev) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := scale .r10) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := plus .r10) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := readWord .r8 .rdi 0 3) rfl (by decide) S4
    rfl rfl rfl (items := [⟨false,addr a.index,8⟩]) obs4 ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := plus .r8) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := writeWord .rax .rsi 0 3) rfl (by decide) S6
    rfl rfl rfl (items := [⟨true,addr a.count,8⟩]) obs6 ?_
  refine copyWord ha he H7 0 (by decide) 3 (by decide) rfl rfl src7 dst7 f7 _ _ ?_
  intro s9 H9 src9 dst9 f9
  refine copyWord ha he H9 1 (by decide) 4 (by decide) rfl rfl src9 dst9 f9 _ _ ?_
  intro s11 H11 src11 dst11 f11
  refine copyWord ha he H11 2 (by decide) 4 (by decide) rfl rfl src11 dst11 f11 _ _ ?_
  intro s13 H13 src13 dst13 f13
  refine copyWord ha he H13 3 (by decide) 4 (by decide) rfl rfl src13 dst13 f13 _ _ ?_
  intro s15 H15 src15 dst15 f15
  refine copyWord ha he H15 4 (by decide) 4 (by decide) rfl rfl src15 dst15 f15 _ _ ?_
  intro s17 H17 src17 dst17 f17
  refine copyWord ha he H17 5 (by decide) 4 (by decide) rfl rfl src17 dst17 f17 _ _ ?_
  intro s19 H19 src19 dst19 f19
  refine copyWord ha he H19 6 (by decide) 4 (by decide) rfl rfl src19 dst19 f19 _ _ ?_
  intro s21 H21 src21 dst21 f21
  refine copyWord ha he H21 7 (by decide) 4 (by decide) rfl rfl src21 dst21 f21 _ _ ?_
  intro s23 H23 src23 dst23 f23
  refine copyWord ha he H23 8 (by decide) 4 (by decide) rfl rfl src23 dst23 f23 _ _ ?_
  intro s25 H25 src25 dst25 f25
  refine copyWord ha he H25 9 (by decide) 4 (by decide) rfl rfl src25 dst25 f25 _ _ ?_
  intro s27 H27 src27 dst27 f27
  refine copyWord ha he H27 10 (by decide) 4 (by decide) rfl rfl src27 dst27 f27 _ _ ?_
  intro s29 H29 src29 dst29 f29
  refine copyWord ha he H29 11 (by decide) 4 (by decide) rfl rfl src29 dst29 f29 _ _ ?_
  intro s31 H31 src31 dst31 f31
  refine copyWord ha he H31 12 (by decide) 4 (by decide) rfl rfl src31 dst31 f31 _ _ ?_
  intro s33 H33 src33 dst33 f33
  refine copyWord ha he H33 13 (by decide) 4 (by decide) rfl rfl src33 dst33 f33 _ _ ?_
  intro s35 H35 src35 dst35 f35
  refine copyWord ha he H35 14 (by decide) 4 (by decide) rfl rfl src35 dst35 f35 _ _ ?_
  intro s37 H37 src37 dst37 f37
  refine copyWord ha he H37 15 (by decide) 4 (by decide) rfl rfl src37 dst37 f37 _ _ ?_
  intro s39 H39 src39 dst39 f39
  refine copyWord ha he H39 16 (by decide) 7 (by decide) rfl rfl src39 dst39 f39 _ _ ?_
  intro s41 H41 src41 dst41 f41
  refine copyWord ha he H41 17 (by decide) 7 (by decide) rfl rfl src41 dst41 f41 _ _ ?_
  intro s43 H43 src43 dst43 f43
  refine copyWord ha he H43 18 (by decide) 7 (by decide) rfl rfl src43 dst43 f43 _ _ ?_
  intro s45 H45 src45 dst45 f45
  refine copyWord ha he H45 19 (by decide) 7 (by decide) rfl rfl src45 dst45 f45 _ _ ?_
  intro s47 H47 src47 dst47 f47
  refine copyWord ha he H47 20 (by decide) 7 (by decide) rfl rfl src47 dst47 f47 _ _ ?_
  intro s49 H49 src49 dst49 f49
  refine copyWord ha he H49 21 (by decide) 7 (by decide) rfl rfl src49 dst49 f49 _ _ ?_
  intro s51 H51 src51 dst51 f51
  refine copyWord ha he H51 22 (by decide) 7 (by decide) rfl rfl src51 dst51 f51 _ _ ?_
  intro s53 H53 src53 dst53 f53
  refine copyWord ha he H53 23 (by decide) 7 (by decide) rfl rfl src53 dst53 f53 _ _ ?_
  intro s55 H55 src55 dst55 f55
  refine copyWord ha he H55 24 (by decide) 7 (by decide) rfl rfl src55 dst55 f55 _ _ ?_
  intro s57 H57 src57 dst57 f57
  refine copyWord ha he H57 25 (by decide) 7 (by decide) rfl rfl src57 dst57 f57 _ _ ?_
  intro s59 H59 src59 dst59 f59
  refine copyWord ha he H59 26 (by decide) 7 (by decide) rfl rfl src59 dst59 f59 _ _ ?_
  intro s61 H61 src61 dst61 f61
  refine copyWord ha he H61 27 (by decide) 7 (by decide) rfl rfl src61 dst61 f61 _ _ ?_
  intro s63 H63 src63 dst63 f63
  refine copyWord ha he H63 28 (by decide) 7 (by decide) rfl rfl src63 dst63 f63 _ _ ?_
  intro s65 H65 src65 dst65 f65
  refine copyWord ha he H65 29 (by decide) 7 (by decide) rfl rfl src65 dst65 f65 _ _ ?_
  intro s67 H67 src67 dst67 f67
  obtain ⟨s68,S67⟩ : ∃ b, b = step zeroStatus s67 := ⟨_,rfl⟩
  obtain ⟨H68,v68⟩ := zeroed H67 S67
  exact prepend ha H67 (loaded ha f67.frame) (op := zeroStatus) rfl (by decide) S67
    rfl rfl rfl (items := []) rfl (done ha 350 rfl (by decide) s68 H68 0 v68 ⟨f67.finish he,f67.frame⟩)

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  unfold accesses at hraw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hraw


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) (he.countFit) (by decide) hp))
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) (he.indexFit) (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := true) (he.countFit) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 0 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 0 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 1 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 1 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 1 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 1 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 2 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 2 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 2 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 2 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 3 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 3 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 3 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 3 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 4 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 4 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 4 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 4 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 5 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 5 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 5 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 5 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 6 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 6 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 6 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 6 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 7 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 7 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 7 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 7 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 8 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 8 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 8 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 8 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 9 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 9 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 9 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 9 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 10 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 10 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 10 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 10 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 11 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 11 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 11 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 11 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 12 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 12 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 12 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 12 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 13 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 13 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 13 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 13 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 14 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 14 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 14 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 14 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 15 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 15 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 15 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 15 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 16 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 16 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 16 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 16 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 17 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 17 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 17 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 17 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 18 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 18 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 18 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 18 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 19 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 19 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 19 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 19 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 20 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 20 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 20 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 20 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 21 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 21 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 21 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 21 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 22 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 22 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 22 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 22 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 23 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 23 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 23 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 23 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 24 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 24 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 24 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 24 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 25 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 25 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 25 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 25 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 26 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 26 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 26 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 26 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 27 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 27 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 27 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 27 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 28 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 28 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 28 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 28 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 29 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 29 < 31)) (by decide) hp)
  · rw [← hwrite];exact allowRead he (by decide : 29 < 30) (accessInside (off := 0) (len := 8) (w := false) (he.srcFit (by decide : 29 < 30)) (by decide) hp)
  · rw [← hwrite];exact offsetWrite (by decide : 30 < 31) (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 30 < 31)) (by decide) hp)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hres.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl 69 }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeDropPeer.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 16000000 in


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038,0x20040,0x30000,0,1⟩
  let mem : Mem := { bytes := (0x20040,1) :: (mkCodeMem base imageBytes).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.index)).set .rsi (addr args.count)).set .rdx (addr args.rows)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20040 8 p ∨ Within 0x30000 240 p); unfold Within; omega
      · change ¬(Within 0x20040 8 p ∨ Within 0x30000 240 p); unfold Within; omega
    · intro p hp
      change Within 0x20040 8 p ∨ Within 0x30000 240 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_drop_peer
