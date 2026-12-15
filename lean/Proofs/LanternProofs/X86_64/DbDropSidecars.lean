import LanternProofs.X86_64.DbDropSidecars.Program
namespace Lantern.X86_64.DbDropSidecars

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDropSidecars Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def rowPath (e : Env) (l : Log) :=
  (e.base+addr 38,storeAt .r8 40 (.reg .rax) 4) ::
  (e.base+addr 42,storeAt .r8 48 (.reg .rax) 4) ::
  (e.base+addr 46,storeAt .r8 56 (.reg .rax) 4) ::
  (e.base+addr 50,storeAt .r8 64 (.reg .rax) 4) ::
  (e.base+addr 54,storeAt .r8 72 (.reg .rax) 4) ::
  (e.base+addr 58,storeAt .r8 80 (.reg .rax) 4) ::
  (e.base+addr 62,increment) ::
  (e.base+addr 66,decrement) ::
  (e.base+addr 70,back) ::
  l

def rowData (a : Args) (n : Nat) (l : List DataAccess) :=
  ⟨true,addr (field a n+0),8⟩ ::
  ⟨true,addr (field a n+8),8⟩ ::
  ⟨true,addr (field a n+16),8⟩ ::
  ⟨true,addr (field a n+24),8⟩ ::
  ⟨true,addr (field a n+32),8⟩ ::
  ⟨true,addr (field a n+40),8⟩ ::
  l

def loopPath (e : Env) : Nat → Log
  | 0 => exitPath e 72
  | left+1 => rowPath e (loopPath e left)

def loopData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => returnData e
  | n,left+1 => rowData a n (loopData e a (n+1) left)

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {k : Nat} (h : At e s k s.mem) (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (op : Enc a.preset k zeroStatus) (ret : Enc a.preset (k+2) returnInstr)
    (ok : Post m a 0 s.mem.read) : Runs e m a s (exitPath e k) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨H,v,_⟩ := i66Write h ht
  have tail := done he ha _ ret.1 ret.2 t H code (by rw [v];exact ok)
  exact prepend ha h code op.1 op.2 ht rfl rfl rfl (items := []) rfl tail

private theorem jump {e : Env} {s t : Cpu} {i j : Nat} {p : Preset}
    (h : At e s i s.mem) (code : bytesLoaded (imageBytes p) e.base s.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,2⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+2) + off = addr j) (bound : j < length p) :
    At e t (if P then j else i+2) s.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + off = e.base + addr j := by rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 2 + off) = true := by
    rw [dest]
    exact (code.2 ⟨j,by rw [bodySize];exact bound⟩).1
  have eq : t = {s with rip := if P then e.base+addr j else e.base+addr (i+2)} := by
    rw [ht,step_jcc cc _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [dest,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem upDstStep {s : Cpu} (h : s.ms = none) :
    X86.step (increment) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) 104 s.flags)).setReg .q .r8
        (s.regs.get .r8 + 104)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,increment,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (increment) s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + 104 ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,upDstStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (decrement) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx
        (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decrement,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (decrement) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx - (1) ∧ Cc.eval .ne b.flags = decide (s.regs.get .rcx ≠ 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,decCountStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
      Flags.subResult,trunc_q,Cpu.setReg]
    apply Bool.eq_iff_iff.mpr
    simp
    bv_omega

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h


private structure Ready (e : Env) (m : Memory) (a : Args) (n i k left : Nat) (s : Cpu) : Prop where
  atPC : At e s k s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  ptr : s.regs.get .r8 = addr (row a n)
  counter : s.regs.get .rcx = addr left
  zero : s.regs.get .rax = 0
  cleared : Clear m a s.mem.read n i

private theorem store {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n i k left : Nat} (h : Ready e m a n i k left s)
    (hi : n < count a) (hd : i+8 ≤ 48)
    (op : Enc a.preset k (storeAt .r8 (40+i) (.reg .rax) 4)) :
    ∃ b, Ready e m a n (i+8) (k+4) left b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s ((e.base+addr k,storeAt .r8 (40+i) (.reg .rax) 4)::l)
        (⟨true,addr (field a n+i),8⟩::acc) := by
  have H := h.atPC
  have ptr : s.regs.get .r8 + addr (40+i) = addr (field a n+i) := by
    rw [h.ptr,← BitVec.ofNat_add,field,Nat.add_assoc]
  obtain ⟨b,hb⟩ : ∃ b, b = step (storeAt .r8 (40+i) (.reg .rax) 4) s := ⟨_,rfl⟩
  have B : At e b (k+4) b.mem := by
    rw [hb,storeStep _ _ H.live]
    exact ⟨H.live,by rw [Cpu.setRip_rip,H.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,H.regs,H.direction,H.fp⟩
  have bm : b.mem = s.mem.writeSize .q (addr (field a n+i)) (addr 0) := by
    rw [hb,storeStep _ _ H.live,ptr,h.zero];rfl
  obtain ⟨img,w⟩ := writeWord ha h.bytes (field a n+i) 0
    (by have := bounds he;have := layout he hi;unfold Fits;omega) (by decide) (allow hi hd)
  refine ⟨b,⟨B,by rw [bm];exact img,by rw [hb,storeStep _ _ H.live];exact h.ptr,
    by rw [hb,storeStep _ _ H.live];exact h.counter,by rw [hb,storeStep _ _ H.live];exact h.zero,
    by rw [bm];exact extend h.cleared hi hd w⟩,?_⟩
  intro l acc rest
  have obs : accessOf (storeAt .r8 (40+i) (.reg .rax) 4) s = [⟨true,addr (field a n+i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,storeAt,Ea.addr,Ea.offset,ptr]
  exact prepend ha H h.bytes op.1 op.2 hb rfl rfl rfl obs rest

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : Cpu} {n left : Nat}
    (h0 : Ready e m a n 0 38 (left+1) s0) (le : n+(left+1) = count a) :
    Runs e m a s0 (loopPath e (left+1)) (loopData e a n (left+1)) := by
  suffices step : ∀ left n s0, Ready e m a n 0 38 (left+1) s0 → n+(left+1) = count a →
      (∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) 0 38 (j+1) b →
       Runs e m a b (loopPath e (j+1)) (loopData e a (n+1) (j+1))) →
      Runs e m a s0 (loopPath e (left+1)) (loopData e a n (left+1)) by
    induction left generalizing n s0 with
    | zero => exact step _ _ _ h0 le (by intros;omega)
    | succ j ih =>
      apply step _ _ _ h0 le
      intro i eq b hb
      cases eq
      exact ih hb (by omega)
  clear h0 le n s0 left
  intro left n s0 h0 le ih
  have hi : n < count a := by omega
  rw [loopPath,loopData]
  obtain ⟨s1,h1,t0⟩ := store he ha h0 hi (by decide) (by exact enc38 _)
  apply t0
  obtain ⟨s2,h2,t1⟩ := store he ha h1 hi (by decide) (by exact enc42 _)
  apply t1
  obtain ⟨s3,h3,t2⟩ := store he ha h2 hi (by decide) (by exact enc46 _)
  apply t2
  obtain ⟨s4,h4,t3⟩ := store he ha h3 hi (by decide) (by exact enc50 _)
  apply t3
  obtain ⟨s5,h5,t4⟩ := store he ha h4 hi (by decide) (by exact enc54 _)
  apply t4
  obtain ⟨s6,h6,t5⟩ := store he ha h5 hi (by decide) (by exact enc58 _)
  apply t5

  let p := a.preset
  obtain ⟨d,ed⟩ : ∃ d, d = step increment s6 := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := upDstWrite h6.atPC ed
  obtain ⟨f,ef⟩ : ∃ f, f = step decrement d := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hd ef
  have cnt : d.regs.get .rcx = addr (left+1) := by rw [sd _ (by decide),h6.counter]
  have neq : Cc.eval .ne f.flags = decide (left ≠ 0) := by
    rw [flags,cnt]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have := bounds he
    constructor
    · intro h hz;apply h;rw [hz];rfl
    · intro h eq
      have hc := congrArg BitVec.toNat eq
      change (left+1) % 2^64 = 1 at hc
      omega
  obtain ⟨g,eg⟩ : ∃ g, g = step back f := ⟨_,rfl⟩
  have code (v : Cpu) (eq : v.mem = s6.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ h6.bytes
  have H : At e f 70 f.mem := hf.self
  obtain ⟨hg,sg⟩ := jump (j := 38) H (code f hf.memory) .ne (-34) eg _ neq
    (by decide) (by unfold length;decide)
  have mem : g.mem = s6.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e left) (loopData e a (n+1) left) by
    have a3 := prepend ha hf (code f hf.memory) (enc70 p).1 (enc70 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (enc66 p).1 (enc66 p).2 ef rfl rfl rfl (items := []) rfl a3
    exact prepend ha h6.atPC h6.bytes (enc62 p).1 (enc62 p).2 ed rfl rfl rfl (items := []) rfl a2
  have cp := advance h6.cleared
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    apply finish he ha hg.self (code g mem) (enc72 p) (enc74 p)
    rw [mem]
    rw [show n+1 = count a by omega] at cp
    exact after he cp
  | succ j =>
    simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,ite_true] at hg
    apply ih j rfl
    refine ⟨hg.self,code g mem,?_,?_,?_,by rw [mem];exact cp⟩
    · rw [sg,sf _ (by decide),vd,h6.ptr,show (104 : Val) = addr 104 from rfl,← BitVec.ofNat_add]
      simp only [row,Nat.mul_succ,Nat.add_assoc]
    · rw [sg,vf,cnt]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1
    · rw [sg,sf _ (by decide),sd _ (by decide),h6.zero]
private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read3 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 3 mem) (hb : b = step (op3) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 7 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op3) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rdi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op3,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read14 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 14 mem) (hb : b = step (op14) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 18 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op14) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rdi + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op14,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read26 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 26 mem) (hb : b = step (op26) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 30 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op26) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdi + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op26,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem compareWrite {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step compare s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .rax = addr n) (y : s.regs.get .rcx = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .be b.flags = decide (n ≤ m) := by
  have hh : step compare s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,compare,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  all_goals
    simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,x,y,
      Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      beq_eq_false_iff_ne,beq_iff_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
    have hz : addr n - addr m = (0 : Val) ↔ n = m := by
      rw [show addr n - addr m = (0 : Val) ↔ addr n = addr m by bv_omega,← BitVec.toNat_inj,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
    simp only [ne_eq,hz]
    omega

private theorem step10 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op10 s) :
    At e b (k+4) mem ∧ b.regs.get .rax = (if Cc.eval .a s.flags then s.regs.get .rcx else s.regs.get .rax) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op10 s = (s.setReg .q .rax (if Cc.eval .a s.flags then s.regs.get .rcx else s.regs.get .rax)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step23 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op23 s) :
    At e b (k+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - s.regs.get .rcx) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op23 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setReg .q .rax (s.regs.get .rax - s.regs.get .rcx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step30 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op30 s) :
    At e b (k+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step op30 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step33 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op33 s) :
    At e b (k+3) mem ∧ b.regs.get .rcx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op33 s = (s.setReg .q .rcx (s.regs.get .rax)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def extraPath (e : Env) (a : Args) : Log :=
  if limit a ≤ a.first then exitPath e 72 else
  (e.base+addr 23,op23) ::
  (e.base+addr 26,op26) ::
  (e.base+addr 30,op30) ::
  (e.base+addr 33,op33) ::
  (e.base+addr 36,zeroStatus) ::
  loopPath e (count a)

def extraData (e : Env) (a : Args) : List DataAccess :=
  if limit a ≤ a.first then returnData e else
  ⟨false,addr (a.db+24),8⟩ :: loopData e a 0 (count a)

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) ::
  (e.base+addr 3,op3) ::
  (e.base+addr 7,compare) ::
  (e.base+addr 10,op10) ::
  (e.base+addr 14,op14) ::
  (e.base+addr 18,compare) ::
  (e.base+addr 21,op21) ::
  extraPath e a

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.request,8⟩ :: ⟨false,addr (a.db+16),8⟩ ::
  ⟨false,addr (a.db+8),8⟩ :: extraData e a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.preset

  have db : e.cpu.regs.get .rdi = addr a.db := ha.2.argValues 0 (by simp [argsList])
  have req : e.cpu.regs.get .rsi = addr a.request := ha.2.argValues 1 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s3,e0⟩ : ∃ s, s = step op0 e.cpu := ⟨_,rfl⟩
  have ptr0 : e.cpu.regs.get .rsi + addr 0 = addr a.request := by rw [req];exact BitVec.add_zero _
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.request a.cutoff ptr0 he.requestFit (by rw [mem,he.cutoffEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr a.request,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,ptr0]
  obtain ⟨s7,e3⟩ : ∃ s, s = step op3 s3 := ⟨_,rfl⟩
  have ptr3 : s3.regs.get .rdi + addr 16 = addr (a.db+16) := by rw [r3 _ (by decide),db,← BitVec.ofNat_add]
  obtain ⟨H7,v7,r7⟩ := read3 H3 e3 (a.db+16) a.stop ptr3 (by unfold Fits;omega) (by rw [mem,he.endEq])
  have acc3 : accessOf op3 s3 = [⟨false,addr (a.db+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op3,readAt,Ea.addr,Ea.offset,ptr3]
  obtain ⟨s10,e7⟩ : ∃ s, s = step compare s7 := ⟨_,rfl⟩

  obtain ⟨H10,r10,cond,_⟩ := compareWrite H7 e7 (by omega : a.cutoff < 2^64)
    (by omega : a.stop < 2^64) (by rw [r7 _ (by decide),v3]) v7
  obtain ⟨s14,e10⟩ : ∃ s, s = step op10 s10 := ⟨_,rfl⟩
  obtain ⟨H14,v14,r14⟩ := step10 H10 e10
  obtain ⟨s18,e14⟩ : ∃ s, s = step op14 s14 := ⟨_,rfl⟩
  have ptr14 : s14.regs.get .rdi + addr 8 = addr (a.db+8) := by rw [r14 _ (by decide),r10,r7 _ (by decide),r3 _ (by decide),db,← BitVec.ofNat_add]
  obtain ⟨H18,v18,r18⟩ := read14 H14 e14 (a.db+8) a.first ptr14 (by unfold Fits;omega) (by rw [mem,he.firstEq])
  have acc14 : accessOf op14 s14 = [⟨false,addr (a.db+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op14,readAt,Ea.addr,Ea.offset,ptr14]
  obtain ⟨s21,e18⟩ : ∃ s, s = step compare s18 := ⟨_,rfl⟩

  have val : s18.regs.get .rax = addr (limit a) := by
    rw [r18 _ (by decide),v14,cond,r10,v7,r7 _ (by decide),v3]
    simp only [decide_eq_true_eq,limit]
    split
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_left (by omega)]
  obtain ⟨H21,r21,_,flag⟩ := compareWrite H18 e18 (by omega : limit a < 2^64)
    (by omega : a.first < 2^64) val v18
  obtain ⟨s23,e21⟩ : ∃ s, s = step op21 s21 := ⟨_,rfl⟩

  obtain ⟨H23,r23⟩ := jump (j := 72) H21.self (by rw [H21.memory];exact code)
    .be 49 e21 _ flag (by decide) (by unfold length;decide)
  rw [H21.memory] at H23
  suffices a23 : Runs e m a s23 (extraPath e a) (extraData e a) by
    have a21 := prepend ha H21 (by rw [H21.memory];exact code) (enc21 p).1 (enc21 p).2 e21 rfl rfl rfl (items := []) rfl a23
    have a18 := prepend ha H18 (by rw [H18.memory];exact code) (enc18 p).1 (enc18 p).2 e18 rfl rfl rfl (items := []) rfl a21
    have a14 := prepend ha H14 (by rw [H14.memory];exact code) (enc14 p).1 (enc14 p).2 e14 rfl rfl rfl acc14 a18
    have a10 := prepend ha H10 (by rw [H10.memory];exact code) (enc10 p).1 (enc10 p).2 e10 rfl rfl rfl (items := []) rfl a14
    have a7 := prepend ha H7 (by rw [H7.memory];exact code) (enc7 p).1 (enc7 p).2 e7 rfl rfl rfl (items := []) rfl a10
    have a3 := prepend ha H3 (by rw [H3.memory];exact code) (enc3 p).1 (enc3 p).2 e3 rfl rfl rfl acc3 a7
    have a0 := prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a3

    exact a0
  unfold extraPath extraData
  split
  next yes =>
    rw [ite_eq_left yes] at H23
    apply finish he ha H23.self (by rw [H23.memory];exact code) (enc72 p) (enc74 p)
    rw [H23.memory,mem]
    apply after he
    rw [show count a = 0 by unfold count;omega]
    exact start m a
  rename_i no
  rw [ite_eq_right no] at H23
  obtain ⟨s26,e23⟩ : ∃ s, s = step op23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,v26,r26⟩ := step23 H23 e23
  obtain ⟨s30,e26⟩ : ∃ s, s = step op26 s26 := ⟨_,rfl⟩
  have ptr26 : s26.regs.get .rdi + addr 24 = addr (a.db+24) := by rw [r26 _ (by decide),r23,r21,r18 _ (by decide),r14 _ (by decide),r10,r7 _ (by decide),r3 _ (by decide),db,← BitVec.ofNat_add]
  obtain ⟨H30,v30,r30⟩ := read26 H26 e26 (a.db+24) a.slots ptr26 (by unfold Fits;omega) (by rw [mem,he.slotsEq])
  have acc26 : accessOf op26 s26 = [⟨false,addr (a.db+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op26,readAt,Ea.addr,Ea.offset,ptr26]
  obtain ⟨s33,e30⟩ : ∃ s, s = step op30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,v33,r33⟩ := step30 H30 e30
  obtain ⟨s36,e33⟩ : ∃ s, s = step op33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,v36,r36⟩ := step33 H33 e33
  obtain ⟨s38,e36⟩ : ∃ s, s = step zeroStatus s36 := ⟨_,rfl⟩
  obtain ⟨H38,v38,r38⟩ := i66Write H36 e36

  have ready : Ready e m a 0 0 38 (count a) s38 := by
    refine ⟨H38.self,by rw [H38.memory];exact code,?_,?_,v38,?_⟩
    · rw [r38 _ (by decide),r36 _ (by decide),v33,v30,r30 _ (by decide),r26 _ (by decide),r23,r21,r18 _ (by decide),r14 _ (by decide),r10,r7 _ (by decide),r3 _ (by decide),db,← BitVec.ofNat_add,Nat.add_comm];rfl
    · rw [r38 _ (by decide),v36,r33 _ (by decide),r30 _ (by decide),v26,r23,r21,val,v18]
      have eq : addr (limit a) = addr (count a) + addr a.first := by
        rw [← BitVec.ofNat_add,show count a + a.first = limit a by unfold count;omega]
      rw [eq,BitVec.add_sub_cancel]
    · rw [H38.memory,mem];exact start m a
  have a38 : Runs e m a s38 (loopPath e (count a)) (loopData e a 0 (count a)) := by
    obtain ⟨i,hi⟩ : ∃ i, count a = i+1 := ⟨count a-1,by unfold count;omega⟩
    rw [hi] at ready ⊢
    exact loop he ha ready (by omega)
  have a36 := prepend ha H36 (by rw [H36.memory];exact code) (enc36 p).1 (enc36 p).2 e36 rfl rfl rfl (items := []) rfl a38
  have a33 := prepend ha H33 (by rw [H33.memory];exact code) (enc33 p).1 (enc33 p).2 e33 rfl rfl rfl (items := []) rfl a36
  have a30 := prepend ha H30 (by rw [H30.memory];exact code) (enc30 p).1 (enc30 p).2 e30 rfl rfl rfl (items := []) rfl a33
  have a26 := prepend ha H26 (by rw [H26.memory];exact code) (enc26 p).1 (enc26 p).2 e26 rfl rfl rfl acc26 a30
  have a23 := prepend ha H23 (by rw [H23.memory];exact code) (enc23 p).1 (enc23 p).2 e23 rfl rfl rfl (items := []) rfl a26
  exact a23
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (x.bytes = 8 ∧ Access a x.write x.address)

private theorem loopAllowed {m : Memory} {a : Args} (e : Env) (he : Entry m a) (n left : Nat)
    (le : n+left = count a) : ∀ x ∈ loopData e a n left, Allowed e a x := by
  induction left generalizing n with
  | zero => exact fun _ hx => .inl (List.mem_singleton.mp hx)
  | succ j ih =>
    intro x hx
    have hi : n < count a := by omega
    simp only [loopData,rowData,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|hx
    · exact .inr ⟨rfl,mark he hi 0 (by decide)⟩
    · exact .inr ⟨rfl,mark he hi 8 (by decide)⟩
    · exact .inr ⟨rfl,mark he hi 16 (by decide)⟩
    · exact .inr ⟨rfl,mark he hi 24 (by decide)⟩
    · exact .inr ⟨rfl,mark he hi 32 (by decide)⟩
    · exact .inr ⟨rfl,mark he hi 40 (by decide)⟩

    · exact ih (n+1) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have read (i : Nat) (h : i+8 ≤ 64) : Access a false (addr (a.db+i)) :=
    fun _ hj => Or.inl (cwWithin he.dbFit (by omega : i+8 ≤ a.extent) hj)
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact .inr ⟨rfl,fun _ hj => Or.inr (cwWithin he.requestFit (by decide : 0+8 ≤ 8) hj)⟩
  · exact .inr ⟨rfl,read 16 (by decide)⟩
  · exact .inr ⟨rfl,read 8 (by decide)⟩
  · unfold extraData at hx
    split at hx
    · exact .inl (List.mem_singleton.mp hx)
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact .inr ⟨rfl,read 24 (by decide)⟩
      · exact loopAllowed e he 0 (count a) (Nat.zero_add _) x hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have j8 := List.mem_range.mp hj
  rcases allowed e m a he x hraw with rfl|⟨bytes,ok⟩
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact ok j (by rw [← bytes];exact j8)

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 2 + 9*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loopPath]
    simp only [rowPath,List.length_cons,ih]
    omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · unfold trace extraPath stepBound
    split <;> simp only [exitPath,pathSize,List.length_nil,List.length_cons] <;> omega
  · simp [trace,observe]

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
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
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


  have same (j : Nat) : loopPath e₁ j = loopPath e₂ j := by
    induction j with
    | zero => simp only [loopPath,exitPath,hp.1]
    | succ i ih => rw [loopPath,loopPath,ih];simp only [rowPath,hp.1]
  have data (z j : Nat) : loopData e₁ a z j = loopData e₂ a z j := by
    induction j generalizing z with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,extraPath,extraData,exitPath,returnData,
    same,data,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.DbDropSidecars.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x30000, 64, 64, 0, 0, 0⟩
  let mem : Mem := { bytes := (0x20038,64) :: (0x20050,64) :: (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.db)).set .rsi (addr args.request)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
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
        rw [bodySize,show length .minimal = 75 from rfl]; bv_omega
      · change ¬(Within 0x20038 64 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;obtain ⟨i,hi,_⟩ := w;exact (Nat.not_lt_zero _ hi).elim
    · intro p hp;obtain ⟨i,hi,_⟩ := hp;exact (Nat.not_lt_zero _ hi).elim

end Lantern.X86_64.DbDropSidecars
