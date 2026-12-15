import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.AppPath.Program
namespace Lantern.X86_64.AppPath

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppPath Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]



def preparePath (e : Env) (a : Args) (n : Nat) (l : Log) :=
  (e.base+addr 49,op49) :: (e.base+addr 52,op52) ::
    (if n = a.size then (e.base+addr 63,op63) :: (e.base+addr 68,op68) :: l
     else (e.base+addr 54,op54) :: (e.base+addr 57,op57) :: (e.base+addr 61,op61) :: l)

def prepareData (a : Args) (n : Nat) (l : List DataAccess) :=
  if n = a.size then l else ⟨false,addr (cursor a n),1⟩ :: l

def loopPath (e : Env) (a : Args) : Nat → Nat → Log
  | _,0 => exitPath e 85
  | n,left+1 => preparePath e a n ((e.base+addr 71,op71) :: (e.base+addr 75,op75) ::
    (e.base+addr 79,op79) :: (e.base+addr 83,op83) :: loopPath e a (n+1) left)

def loopData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => returnData e
  | n,left+1 => prepareData a n (⟨true,addr (dst a+n),1⟩ :: loopData e a (n+1) left)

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


private theorem upSrcStep {s : Cpu} (h : s.ms = none) :
    X86.step (op57) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi
        (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op57) s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + 1 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upDstStep {s : Cpu} (h : s.ms = none) :
    X86.step (op75) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) 1 s.flags)).setReg .q .r8
        (s.regs.get .r8 + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op75) s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + 1 ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,upDstStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (op79) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) (1) s.flags)).setReg .q .rax
        (s.regs.get .rax - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op79,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op79) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax - (1) ∧ Cc.eval .ne b.flags = decide (s.regs.get .rax ≠ 1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,decCountStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _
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


private theorem op54Step {s : Cpu} (h : s.ms = none) :
    X86.step op54 s =
      (s.setReg .q .rcx ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rcx { base := some .rdi } 3 rfl
  rw [op54,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]


private theorem op71Step {s : Cpu} (h : s.ms = none) :
    X86.step op71 s = (s.writeMem .b (s.regs.get .r8 + 8#64)
      (s.getReg .b .rcx)).setRip (s.rip+4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem] <;> rfl

private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 4 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read18 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 18 mem) (hb : b = step (op18) s)
    (loc v : Nat) (ptr : s.regs.get .rcx + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 22 mem ∧ b.regs.get .r10 = addr v ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step (op18) s = (s.setReg .q .r10 (s.mem.readSize .q
      (s.regs.get .rcx + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op18,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read37 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 37 mem) (hb : b = step (op37) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 40 mem ∧ b.regs.get .rsi = addr v ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have hh : step (op37) s = (s.setReg .q .rsi (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op37,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read43 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 43 mem) (hb : b = step (op43) s)
    (loc v : Nat) (ptr : s.regs.get .rcx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 46 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op43) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rcx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op43,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem compare10 {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op10 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .r9 = addr n) (y : s.regs.get .rax = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .be b.flags = decide (n ≤ m) := by
  have hh : step op10 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rax) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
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

private theorem compare22 {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op22 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .r9 = addr n) (y : s.regs.get .r10 = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .be b.flags = decide (n ≤ m) := by
  have hh : step op22 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r10) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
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

private theorem step15 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op15 s) :
    At e b (k+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - s.regs.get .rax) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step op15 s = ((s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rax) s.flags)).setReg .q .r9 (s.regs.get .r9 - s.regs.get .rax)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step31 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op31 s) :
    At e b (k+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r10) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op31 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r10)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step40 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op40 s) :
    At e b (k+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rsi) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op40 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rsi) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rsi)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step46 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op46 s) :
    At e b (k+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + s.regs.get .rcx) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op46 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags)).setReg .q .rdx (s.regs.get .rdx + s.regs.get .rcx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step4 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op4 s) :
    At e b (k+6) mem ∧ b.regs.get .r9 = 4096 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step op4 s = (s.setReg .d .r9 4096).setRip (s.rip+6) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem step63 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op63 s) :
    At e b (k+5) mem ∧ b.regs.get .rcx = 47 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op63 s = (s.setReg .d .rcx 47).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem step88 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op88 s) :
    At e b (k+5) mem ∧ b.regs.get .rax = 4097 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op88 s = (s.setReg .d .rax 4097).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem step68 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op68 s) :
    At e b (k+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdx) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op68 s = (s.setReg .q .rdi (s.regs.get .rdx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upCutStep {s : Cpu} (h : s.ms = none) :
    X86.step (op27) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) 1 s.flags)).setReg .q .r10
        (s.regs.get .r10 + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upCutWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op27) s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 + 1 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,upCutStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem cmp49 {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op49 s) {n m : Nat}
    (x : s.regs.get .rax = addr n) (y : s.regs.get .r10 = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .e b.flags = decide (addr n = addr m) := by
  have hh : step op49 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩

  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,x,y,
    Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

private theorem skip {e : Env} {s t : Cpu} {p : Preset}
    (h : At e s 61 s.mem) (code : bytesLoaded (imageBytes p) e.base s.mem)
    (ht : t = step op61 s) : At e t 71 s.mem ∧ t.regs = s.regs := by
  have dest : s.rip + addr 2 + 8 = e.base + addr 71 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + 8) = true := by
    rw [dest];exact (code.2 ⟨71,by rw [bodySize];unfold length;decide⟩).1
  rw [ht,op61,step_jmp_rel 8 h.live canon]
  refine ⟨⟨h.live,dest,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private structure Ready (e : Env) (m : Memory) (a : Args) (n left : Nat) (s : Cpu) : Prop where
  atPC : At e s 49 s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  srcPtr : s.regs.get .rdi = addr (cursor a n)
  ptr : s.regs.get .r8 = addr (a.path+n)
  counter : s.regs.get .rax = addr left
  name : s.regs.get .rdx = addr (leaf a)
  cut : s.regs.get .r10 = addr (a.len+1)
  done : Progress m a s.mem.read n


private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n left : Nat} (h : Ready e m a n left s) (hi : n < count a) (le : n+left = count a) :
    ∃ b, At e b 71 s.mem ∧ b.regs.get .rdi = addr (cursor a (n+1)) ∧
      b.regs.get .r8 = addr (a.path+n) ∧ b.regs.get .rax = addr left ∧
      b.regs.get .rdx = addr (leaf a) ∧ b.regs.get .r10 = addr (a.len+1) ∧
      b.regs.get .rcx = (item m a n).setWidth 64 ∧
      ∀ l acc, Runs e m a b l acc → Runs e m a s (preparePath e a n l) (prepareData a n acc) := by
  let p := a.preset
  have H49 := h.atPC
  have code := h.bytes
  obtain ⟨s52,e49⟩ : ∃ t, t = step op49 s := ⟨_,rfl⟩
  obtain ⟨H52,r52,flag⟩ := cmp49 H49 e49 h.counter h.cut
  simp only [separator he le (by omega)] at flag
  obtain ⟨b,hb⟩ : ∃ b, b = step op52 s52 := ⟨_,rfl⟩
  obtain ⟨B,rb⟩ := jump (j := 63) H52.self (by rw [H52.memory];exact code : bytesLoaded (imageBytes a.preset) e.base s52.mem)
    .e 9 hb _ flag (by decide) (by unfold length;decide)
  rw [H52.memory] at B
  suffices branch : ∃ t, At e t 71 s.mem ∧ t.regs.get .rdi = addr (cursor a (n+1)) ∧
      t.regs.get .r8 = addr (a.path+n) ∧ t.regs.get .rax = addr left ∧
      t.regs.get .rdx = addr (leaf a) ∧ t.regs.get .r10 = addr (a.len+1) ∧
      t.regs.get .rcx = (item m a n).setWidth 64 ∧
      ∀ l acc, Runs e m a t l acc → Runs e m a b
        (if n = a.size then (e.base+addr 63,op63) :: (e.base+addr 68,op68) :: l
         else (e.base+addr 54,op54) :: (e.base+addr 57,op57) :: (e.base+addr 61,op61) :: l)
        (prepareData a n acc) by
    obtain ⟨t,T,src,out,cnt,name,cut,val,pre⟩ := branch
    refine ⟨t,T,src,out,cnt,name,cut,val,?_⟩
    intro l acc rest
    have a52 := prepend ha H52 (by rw [H52.memory];exact code) (enc52 p).1 (enc52 p).2 hb rfl rfl rfl (items := []) rfl (pre _ _ rest)
    exact prepend ha H49 code (enc49 p).1 (enc49 p).2 e49 rfl rfl rfl (items := []) rfl a52
  have bc : bytesLoaded (imageBytes a.preset) e.base b.mem := by rw [B.memory];exact code
  by_cases eq : n = a.size
  · rw [ite_eq_left eq] at B
    obtain ⟨s68,e63⟩ : ∃ s, s = step op63 b := ⟨_,rfl⟩
    obtain ⟨H68,v68,r68⟩ := step63 B e63
    obtain ⟨s71,e68⟩ : ∃ s, s = step op68 s68 := ⟨_,rfl⟩
    obtain ⟨H71,v71,r71⟩ := step68 H68 e68
    refine ⟨s71,H71,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [v71,r68 _ (by decide),rb,r52,h.name,eq,cursor_sep]
    · rw [r71 _ (by decide), r68 _ (by decide), rb, r52, h.ptr]
    · rw [r71 _ (by decide), r68 _ (by decide), rb, r52, h.counter]
    · rw [r71 _ (by decide), r68 _ (by decide), rb, r52, h.name]
    · rw [r71 _ (by decide), r68 _ (by decide), rb, r52, h.cut]

    · rw [r71 _ (by decide),v68,item,ite_eq_left eq];rfl
    · intro l acc rest
      rw [ite_eq_left eq,prepareData,ite_eq_left eq]
      have a68 := prepend ha H68 (by rw [H68.memory];exact code) (enc68 p).1 (enc68 p).2 e68 rfl rfl rfl (items := []) rfl rest
      exact prepend ha B bc (enc63 p).1 (enc63 p).2 e63 rfl rfl rfl (items := []) rfl a68
  · rw [ite_eq_right eq] at B
    obtain ⟨s57,e54⟩ : ∃ s, s = step op54 b := ⟨_,rfl⟩
    have H57 : At e s57 57 s.mem := by
      rw [e54,op54Step B.live]
      refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
      intro g _ _ hg _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    have ptr : b.regs.get .rdi = addr (cursor a n) := by rw [rb,r52,h.srcPtr]
    have val : s57.regs.get .rcx = (item m a n).setWidth 64 := by
      rw [e54,op54Step B.live,B.memory,ptr,← readByte he h.done hi eq];rfl
    obtain ⟨s61,e57⟩ : ∃ s, s = step op57 s57 := ⟨_,rfl⟩
    obtain ⟨H61,v61,r61⟩ := upSrcWrite H57 e57
    obtain ⟨s71,e61⟩ : ∃ s, s = step op61 s61 := ⟨_,rfl⟩
    have c61 : bytesLoaded (imageBytes a.preset) e.base s61.mem := by rw [H61.memory];exact code
    obtain ⟨H71,r71⟩ := skip H61.self c61 e61
    rw [H61.memory] at H71
    refine ⟨s71,H71,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [r71,v61,show s57.regs.get .rdi = b.regs.get .rdi by rw [e54,op54Step B.live];rfl,ptr,
        show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add,← cursor_step eq]
    · rw [r71,r61 _ (by decide),show s57.regs.get .r8 = b.regs.get .r8 by rw [e54,op54Step B.live];rfl,rb,r52,h.ptr]
    · rw [r71,r61 _ (by decide),show s57.regs.get .rax = b.regs.get .rax by rw [e54,op54Step B.live];rfl,rb,r52,h.counter]
    · rw [r71,r61 _ (by decide),show s57.regs.get .rdx = b.regs.get .rdx by rw [e54,op54Step B.live];rfl,rb,r52,h.name]
    · rw [r71,r61 _ (by decide),show s57.regs.get .r10 = b.regs.get .r10 by rw [e54,op54Step B.live];rfl,rb,r52,h.cut]

    · rw [r71,r61 _ (by decide),val]
    · intro l acc rest
      rw [ite_eq_right eq,prepareData,ite_eq_right eq]
      have rd : accessOf op54 b = [⟨false,addr (cursor a n),1⟩] := by
        simp [accessOf,dataAccesses,operandAccess,op54,Ea.addr,Ea.offset,ptr]
      have a61 := prepend ha H61 c61 (enc61 p).1 (enc61 p).2 e61 rfl rfl rfl (items := []) rfl rest
      have a57 := prepend ha H57 (by rw [H57.memory];exact code) (enc57 p).1 (enc57 p).2 e57 rfl rfl rfl (items := []) rfl a61
      exact prepend ha B bc (enc54 p).1 (enc54 p).2 e54 rfl rfl rfl rd a57

private theorem copyByte {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n left : Nat} (h : Ready e m a n left s) (hi : n < count a) (le : n+left = count a) :

    ∃ b, At e b 75 b.mem ∧ bytesLoaded (imageBytes a.preset) e.base b.mem ∧
      b.regs.get .rdi = addr (cursor a (n+1)) ∧ b.regs.get .r8 = addr (a.path+n) ∧
      b.regs.get .rax = addr left ∧ b.regs.get .rdx = addr (leaf a) ∧ b.regs.get .r10 = addr (a.len+1) ∧
      Progress m a b.mem.read (n+1) ∧ ∀ l acc, Runs e m a b l acc →
        Runs e m a s (preparePath e a n ((e.base+addr 71,op71)::l))
          (prepareData a n (⟨true,addr (dst a+n),1⟩ :: acc)) := by
  obtain ⟨v,V,source,out,cnt,name,cut,value,pre⟩ := prepare he ha h hi le
  obtain ⟨b,hb⟩ : ∃ b, b = step op71 v := ⟨_,rfl⟩
  have B : At e b 75 b.mem := by
    rw [hb,op71Step V.live]
    exact ⟨V.live,by rw [Cpu.setRip_rip,V.pc,BitVec.add_assoc];rfl,rfl,V.regs,V.direction,V.fp⟩
  have ptr : v.regs.get .r8 + 8#64 = addr (dst a+n) := by
    rw [out,show 8#64 = addr 8 from rfl,← BitVec.ofNat_add,
      show a.path+n+8 = dst a+n by unfold dst;omega]
  have bm : b.mem = s.mem.writeSize .b (addr (dst a+n)) ((item m a n).setWidth 64) := by
    rw [hb,op71Step V.live,ptr]
    simp [Cpu.setRip,Cpu.writeMem,Cpu.getReg,Value.trunc,value,V.memory]
    have mask : ∀ x : BitVec 8, x.setWidth 64 &&& Size.b.mask = x.setWidth 64 := by decide
    rw [mask]
  have outside : ∀ q, q ≠ addr (dst a+n) → b.mem.read q = s.mem.read q := by
    intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
    intro i hi;rw [show i = 0 by omega];simpa using ne
  have done : Progress m a b.mem.read (n+1) := by
    apply advance he h.done hi _ outside
    rw [bm]
    simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read]
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by have := bounds he;omega) hi)
  have img : bytesLoaded (imageBytes a.preset) e.base b.mem := by
    refine ⟨h.bytes.1,fun j => ⟨(h.bytes.2 j).1,?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    rw [outside (e.base + addr j.val) (fun eq => ha.2.dataApart _ (by rw [eq];exact hw) inCode)]
    exact (h.bytes.2 j).2

  refine ⟨b,B,img,?_,?_,?_,?_,?_,done,?_⟩
  · rw [hb,op71Step V.live];exact source
  · rw [hb,op71Step V.live];exact out
  · rw [hb,op71Step V.live];exact cnt
  · rw [hb,op71Step V.live];exact name
  · rw [hb,op71Step V.live];exact cut

  intro l acc rest
  have wr : accessOf op71 v = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op71,Ea.addr,Ea.offset,ptr]
  have code : bytesLoaded (imageBytes a.preset) e.base v.mem := V.memory.symm ▸ h.bytes
  exact pre _ _ (prepend ha V code (enc71 _).1 (enc71 _).2 hb rfl rfl rfl wr rest)

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : Cpu} {n left : Nat}
    (h0 : Ready e m a n (left+1) s0) (le : n+(left+1) = count a) :
    Runs e m a s0 (loopPath e a n (left+1)) (loopData e a n (left+1)) := by
  suffices step : ∀ left n s0, Ready e m a n (left+1) s0 → n+(left+1) = count a →
      (∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b →
       Runs e m a b (loopPath e a (n+1) (j+1)) (loopData e a (n+1) (j+1))) →
      Runs e m a s0 (loopPath e a n (left+1)) (loopData e a n (left+1)) by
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

  obtain ⟨c,hc,code0,source,ptr,cnt0,name,cut,done,pre⟩ := copyByte he ha h0 hi le
  apply pre
  let p := a.preset
  obtain ⟨d,ed⟩ : ∃ d, d = step op75 c := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := upDstWrite hc ed
  obtain ⟨f,ef⟩ : ∃ f, f = step op79 d := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hd ef
  have cnt : d.regs.get .rax = addr (left+1) := by rw [sd _ (by decide),cnt0]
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
  obtain ⟨g,eg⟩ : ∃ g, g = step op83 f := ⟨_,rfl⟩
  have code (v : Cpu) (eq : v.mem = c.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ code0
  have H : At e f 83 f.mem := hf.self
  obtain ⟨hg,sg⟩ := jump (j := 49) H (code f hf.memory) .ne (-36) eg _ neq
    (by decide) (by unfold length;decide)
  have mem : g.mem = c.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e a (n+1) left) (loopData e a (n+1) left) by
    have a3 := prepend ha hf (code f hf.memory) (enc83 p).1 (enc83 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (enc79 p).1 (enc79 p).2 ef rfl rfl rfl (items := []) rfl a3

    exact prepend ha hc code0 (enc75 p).1 (enc75 p).2 ed rfl rfl rfl (items := []) rfl a2
  have cp := done
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    apply finish he ha hg.self (code g mem) (enc85 p) (enc87 p)
    rw [mem]
    rw [show n+1 = count a by omega] at cp
    exact after he cp
  | succ j =>
    simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,ite_true] at hg
    apply ih j rfl

    refine ⟨hg.self,code g mem,?_,?_,?_,?_,?_,by rw [mem];exact cp⟩
    · rw [sg,sf _ (by decide),sd _ (by decide),source]
    · rw [sg,sf _ (by decide),vd,ptr,show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add]
      simp only [Nat.add_assoc]
    · rw [sg,vf,cnt]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1

    · rw [sg,sf _ (by decide),sd _ (by decide),name]
    · rw [sg,sf _ (by decide),sd _ (by decide),cut]


def extraPath (e : Env) (a : Args) : Log :=
  (e.base+addr 37,op37) :: (e.base+addr 40,op40) :: (e.base+addr 43,op43) :: (e.base+addr 46,op46) :: loopPath e a 0 (count a)

def extraData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr a.slice,8⟩ :: ⟨false,addr a.more,8⟩ :: loopData e a 0 (count a)

def failPath (e : Env) : Log := (e.base+addr 88,op88) :: (e.base+addr 93,op93) :: exitPath e 96
def failData (e : Env) (a : Args) : List DataAccess := ⟨true,addr a.path,8⟩ :: returnData e

def tailPath (e : Env) (a : Args) : Log :=
  if 4096-a.size ≤ a.len then failPath e else (e.base+addr 27,op27) :: (e.base+addr 31,op31) :: (e.base+addr 34,op34) :: extraPath e a

def tailData (e : Env) (a : Args) : List DataAccess :=
  if 4096-a.size ≤ a.len then failData e a else ⟨true,addr a.path,8⟩ :: extraData e a

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) :: (e.base+addr 4,op4) :: (e.base+addr 10,op10) :: (e.base+addr 13,op13) ::
  (if 4096 ≤ a.size then failPath e else (e.base+addr 15,op15) :: (e.base+addr 18,op18) :: (e.base+addr 22,op22) :: (e.base+addr 25,op25) :: tailPath e a)

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.slice+8),8⟩ ::
  (if 4096 ≤ a.size then failData e a else ⟨false,addr (a.more+8),8⟩ :: tailData e a)

private theorem word34 {s : Cpu} (h : s.ms = none) :
    step op34 s = (s.writeMem .q (s.regs.get .r8) (s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op34,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem word93 {s : Cpu} (h : s.ms = none) :
    step op93 s = (s.writeMem .q (s.regs.get .r8) (s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op93,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl


private theorem copyStart {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {buf : Mem} (code : bytesLoaded (imageBytes a.preset) e.base buf)
    (done : Progress m a buf.read 0) {s37 : Cpu} (H37 : At e s37 37 buf) (nz : count a ≠ 0)
    (ptr : s37.regs.get .rdi = addr a.bytes) (desc : s37.regs.get .rsi = addr a.slice)
    (name : s37.regs.get .rdx = addr a.name) (more : s37.regs.get .rcx = addr a.more)
    (line : s37.regs.get .r8 = addr a.path) (cap : s37.regs.get .rax = addr (count a))
    (cut : s37.regs.get .r10 = addr (a.len+1)) :
    Runs e m a s37 (extraPath e a) (extraData e a) := by
  let p := a.preset
  have bd := bounds he
  obtain ⟨s40,e37⟩ : ∃ t, t = step op37 s37 := ⟨_,rfl⟩

  obtain ⟨H40,v40,r40⟩ := read37 H37 e37 a.slice a.offset (by rw [desc];exact BitVec.add_zero _)
    (by unfold Fits;omega) (offset_after he done)
  have acc37 : accessOf op37 s37 = [⟨false,addr a.slice,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op37,readAt,Ea.addr,Ea.offset,desc]
  obtain ⟨s43,e40⟩ : ∃ t, t = step op40 s40 := ⟨_,rfl⟩
  obtain ⟨H43,v43,r43⟩ := step40 H40 e40
  obtain ⟨s46,e43⟩ : ∃ t, t = step op43 s43 := ⟨_,rfl⟩

  have loc : s43.regs.get .rcx = addr a.more := by rw [r43 _ (by decide),r40 _ (by decide),more]
  obtain ⟨H46,v46,r46⟩ := read43 H43 e43 a.more a.bias (by rw [loc];exact BitVec.add_zero _)
    (by unfold Fits;omega) (bias_after he done)
  have acc43 : accessOf op43 s43 = [⟨false,addr a.more,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op43,readAt,Ea.addr,Ea.offset,loc]
  obtain ⟨s49,e46⟩ : ∃ t, t = step op46 s46 := ⟨_,rfl⟩
  obtain ⟨H49,v49,r49⟩ := step46 H46 e46

  have ready : Ready e m a 0 (count a) s49 := by
    refine ⟨H49.self,by rw [H49.memory];exact code,?_,?_,?_,?_,?_,?_⟩
    · rw [r49 _ (by decide),r46 _ (by decide),v43,v40,r40 _ (by decide),ptr,← BitVec.ofNat_add,cursor_start];rfl
    · rw [r49 _ (by decide), r46 _ (by decide), r43 _ (by decide), r40 _ (by decide), line];rfl
    · rw [r49 _ (by decide), r46 _ (by decide), r43 _ (by decide), r40 _ (by decide), cap]
    · rw [v49,v46,r46 _ (by decide),r43 _ (by decide),r40 _ (by decide),name,← BitVec.ofNat_add];rfl
    · rw [r49 _ (by decide), r46 _ (by decide), r43 _ (by decide), r40 _ (by decide), cut]
    · rw [H49.memory];exact done
  have a49 : Runs e m a s49 (loopPath e a 0 (count a)) (loopData e a 0 (count a)) := by
    obtain ⟨j,eq⟩ : ∃ j, count a = j+1 := ⟨count a-1,by omega⟩
    rw [eq] at ready ⊢
    exact loop he ha ready (by omega)
  have a46 := prepend ha H46 (by rw [H46.memory];exact code) (enc46 p).1 (enc46 p).2 e46 rfl rfl rfl (items := []) rfl a49
  have a43 := prepend ha H43 (by rw [H43.memory];exact code) (enc43 p).1 (enc43 p).2 e43 rfl rfl rfl acc43 a46
  have a40 := prepend ha H40 (by rw [H40.memory];exact code) (enc40 p).1 (enc40 p).2 e40 rfl rfl rfl (items := []) rfl a43
  have a37 := prepend ha H37 (by rw [H37.memory];exact code) (enc37 p).1 (enc37 p).2 e37 rfl rfl rfl acc37 a40
  exact a37

private theorem overflow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s88 : Cpu} (H88 : At e s88 88 e.cpu.mem) (line : s88.regs.get .r8 = addr a.path)
    (big : 4096 < width a) : Runs e m a s88 (failPath e) (failData e a) := by
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  let p := a.preset
  have bd := bounds he
  obtain ⟨s93,e88⟩ : ∃ t, t = step op88 s88 := ⟨_,rfl⟩
  obtain ⟨H93,v93,r93⟩ := step88 H88 e88

  have loc : s93.regs.get .r8 = addr a.path := by rw [r93 _ (by decide),line]
  have val : s93.regs.get .rax = addr (total a) := by rw [v93,(longPath big).2];rfl
  obtain ⟨s96,e93⟩ : ∃ s, s = step op93 s93 := ⟨_,rfl⟩
  let buf := e.cpu.mem.writeSize .q (addr a.path) (addr (total a))
  have H96 : At e s96 96 buf := by
    rw [e93,word93 H93.live,loc,val]
    refine ⟨H93.live,by rw [Cpu.setRip_rip,H93.pc,BitVec.add_assoc];rfl,?_,H93.regs,H93.direction,H93.fp⟩
    change s93.mem.writeSize _ _ _ = _
    rw [H93.memory]
  have r96 : s96.regs = s93.regs := by rw [e93,word93 H93.live];rfl
  have acc93 : accessOf op93 s93 = [⟨true,addr a.path,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op93,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.path (total a) (by unfold Fits;omega)
    (by omega) (fun _ hp => .inl hp)
  have progress : Progress m a buf.read 0 := by rw [← mem];exact start w

  have post : Post m a 0 s96.mem.read := by rw [H96.memory];apply after he;rw [(longPath big).1];exact progress
  have a96 := finish he ha H96.self (by rw [H96.memory];exact img) (enc96 p) (enc98 p) post
  have a93 := prepend ha H93 (by rw [H93.memory];exact code) (enc93 p).1 (enc93 p).2 e93 rfl rfl rfl acc93 a96
  have a88 := prepend ha H88 (by rw [H88.memory];exact code) (enc88 p).1 (enc88 p).2 e88 rfl rfl rfl (items := []) rfl a93
  exact a88

private theorem success {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s27 : Cpu} (H27 : At e s27 27 e.cpu.mem)
    (ptr : s27.regs.get .rdi = addr a.bytes) (desc : s27.regs.get .rsi = addr a.slice)
    (name : s27.regs.get .rdx = addr a.name) (more : s27.regs.get .rcx = addr a.more)
    (line : s27.regs.get .r8 = addr a.path) (size : s27.regs.get .rax = addr a.size)
    (len : s27.regs.get .r10 = addr a.len) (small : width a ≤ 4096) :
    Runs e m a s27 ((e.base+addr 27,op27) :: (e.base+addr 31,op31) :: (e.base+addr 34,op34) :: extraPath e a)
      (⟨true,addr a.path,8⟩ :: extraData e a) := by
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  let p := a.preset
  have bd := bounds he
  obtain ⟨hc,ht,pos⟩ := shortPath small
  obtain ⟨s31,e27⟩ : ∃ t, t = step op27 s27 := ⟨_,rfl⟩
  obtain ⟨H31,v31,r31⟩ := upCutWrite H27 e27
  obtain ⟨s34,e31⟩ : ∃ t, t = step op31 s31 := ⟨_,rfl⟩
  obtain ⟨H34,v34,r34⟩ := step31 H31 e31

  have length : s31.regs.get .r10 = addr (a.len+1) := by
    rw [v31,len,show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add]
  have loc : s34.regs.get .r8 = addr a.path := by rw [r34 _ (by decide),r31 _ (by decide),line]
  have val : s34.regs.get .rax = addr (total a) := by
    rw [v34,length,r31 _ (by decide),size,← BitVec.ofNat_add,ht];rfl
  obtain ⟨s37,e34⟩ : ∃ s, s = step op34 s34 := ⟨_,rfl⟩
  let buf := e.cpu.mem.writeSize .q (addr a.path) (addr (total a))
  have H37 : At e s37 37 buf := by
    rw [e34,word34 H34.live,loc,val]
    refine ⟨H34.live,by rw [Cpu.setRip_rip,H34.pc,BitVec.add_assoc];rfl,?_,H34.regs,H34.direction,H34.fp⟩
    change s34.mem.writeSize _ _ _ = _
    rw [H34.memory]
  have r37 : s37.regs = s34.regs := by rw [e34,word34 H34.live];rfl
  have acc34 : accessOf op34 s34 = [⟨true,addr a.path,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op34,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.path (total a) (by unfold Fits;omega)
    (by omega) (fun _ hp => .inl hp)
  have progress : Progress m a buf.read 0 := by rw [← mem];exact start w

  have a37 : Runs e m a s37 (extraPath e a) (extraData e a) := by
    refine copyStart he ha img progress H37 (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [r37, r34 _ (by decide), r31 _ (by decide), ptr]
    · rw [r37, r34 _ (by decide), r31 _ (by decide), desc]
    · rw [r37, r34 _ (by decide), r31 _ (by decide), name]
    · rw [r37, r34 _ (by decide), r31 _ (by decide), more]

    · rw [r37,loc]
    · rw [r37,val,hc,ht]
    · rw [r37,r34 _ (by decide),length]
  have a34 := prepend ha H34 (by rw [H34.memory];exact code) (enc34 p).1 (enc34 p).2 e34 rfl rfl rfl acc34 a37
  have a31 := prepend ha H31 (by rw [H31.memory];exact code) (enc31 p).1 (enc31 p).2 e31 rfl rfl rfl (items := []) rfl a34
  have a27 := prepend ha H27 (by rw [H27.memory];exact code) (enc27 p).1 (enc27 p).2 e27 rfl rfl rfl (items := []) rfl a31
  exact a27

private theorem suffix {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s15 : Cpu} (H15 : At e s15 15 e.cpu.mem)
    (bytes : s15.regs.get .rdi = addr a.bytes) (desc : s15.regs.get .rsi = addr a.slice)
    (name : s15.regs.get .rdx = addr a.name) (more : s15.regs.get .rcx = addr a.more)
    (line : s15.regs.get .r8 = addr a.path) (size : s15.regs.get .rax = addr a.size)
    (limit : s15.regs.get .r9 = addr 4096) (small : ¬4096 ≤ a.size) :
    Runs e m a s15 ((e.base+addr 15,op15) :: (e.base+addr 18,op18) :: (e.base+addr 22,op22) ::
      (e.base+addr 25,op25) :: tailPath e a) (⟨false,addr (a.more+8),8⟩ :: tailData e a) := by
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  let p := a.preset
  have bd := bounds he
  obtain ⟨s18,e15⟩ : ∃ t, t = step op15 s15 := ⟨_,rfl⟩
  obtain ⟨H18,v18,r18⟩ := step15 H15 e15
  obtain ⟨s22,e18⟩ : ∃ t, t = step op18 s18 := ⟨_,rfl⟩

  have loc : s18.regs.get .rcx + addr 8 = addr (a.more+8) := by rw [r18 _ (by decide),more,← BitVec.ofNat_add]
  obtain ⟨H22,v22,r22⟩ := read18 H18 e18 (a.more+8) a.len loc (by unfold Fits;omega) (by rw [mem,he.lenEq])
  have acc18 : accessOf op18 s18 = [⟨false,addr (a.more+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op18,readAt,Ea.addr,Ea.offset,loc]
  have remaining : s22.regs.get .r9 = addr (4096-a.size) := by
    have add : addr (4096-a.size) + addr a.size = addr 4096 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [r22 _ (by decide),v18,size,limit,← add,BitVec.add_sub_cancel]
  obtain ⟨s25,e22⟩ : ∃ t, t = step op22 s22 := ⟨_,rfl⟩

  obtain ⟨H25,r25,_,flag⟩ := compare22 H22 e22 (by omega : 4096-a.size < 2^64) (by omega : a.len < 2^64) remaining v22
  obtain ⟨s27,e25⟩ : ∃ t, t = step op25 s25 := ⟨_,rfl⟩

  obtain ⟨H27,r27⟩ := jump (j := 88) H25.self (by rw [H25.memory];exact code : bytesLoaded (imageBytes a.preset) e.base s25.mem)
    .be 61 e25 _ flag (by decide) (by unfold length;decide)
  rw [H25.memory] at H27
  have path : s27.regs.get .r8 = addr a.path := by rw [r27,r25,r22 _ (by decide),r18 _ (by decide),line]
  have a27 : Runs e m a s27 (tailPath e a) (tailData e a) := by
    unfold tailPath tailData
    by_cases big : 4096-a.size ≤ a.len
    · simp only [ite_eq_left big] at H27 ⊢
      exact overflow he ha H27 path (by unfold width;omega)
    simp only [ite_eq_right big] at H27 ⊢
    refine success he ha H27 ?_ ?_ ?_ ?_ path ?_ ?_ (by unfold width;omega)
    · rw [r27, r25, r22 _ (by decide), r18 _ (by decide), bytes]
    · rw [r27, r25, r22 _ (by decide), r18 _ (by decide), desc]
    · rw [r27, r25, r22 _ (by decide), r18 _ (by decide), name]
    · rw [r27, r25, r22 _ (by decide), r18 _ (by decide), more]
    · rw [r27, r25, r22 _ (by decide), r18 _ (by decide), size]

    · rw [r27,r25,v22]
  have a25 := prepend ha H25 (by rw [H25.memory];exact code) (enc25 p).1 (enc25 p).2 e25 rfl rfl rfl (items := []) rfl a27
  have a22 := prepend ha H22 (by rw [H22.memory];exact code) (enc22 p).1 (enc22 p).2 e22 rfl rfl rfl (items := []) rfl a25
  have a18 := prepend ha H18 (by rw [H18.memory];exact code) (enc18 p).1 (enc18 p).2 e18 rfl rfl rfl acc18 a22
  have a15 := prepend ha H15 (by rw [H15.memory];exact code) (enc15 p).1 (enc15 p).2 e15 rfl rfl rfl (items := []) rfl a18
  exact a15
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.preset

  have bytes : e.cpu.regs.get .rdi = addr a.bytes := ha.2.argValues 0 (by simp [argsList])
  have desc : e.cpu.regs.get .rsi = addr a.slice := ha.2.argValues 1 (by simp [argsList])
  have name : e.cpu.regs.get .rdx = addr a.name := ha.2.argValues 2 (by simp [argsList])
  have more : e.cpu.regs.get .rcx = addr a.more := ha.2.argValues 3 (by simp [argsList])
  have line : e.cpu.regs.get .r8 = addr a.path := ha.2.argValues 4 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s4,e0⟩ : ∃ s, s = step op0 e.cpu := ⟨_,rfl⟩
  have ptr0 : e.cpu.regs.get .rsi + addr 8 = addr (a.slice+8) := by rw [desc,← BitVec.ofNat_add]
  obtain ⟨H4,v4,r4⟩ := read0 H0 e0 (a.slice+8) a.size ptr0 (by unfold Fits;omega) (by rw [mem,he.sizeEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr (a.slice+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,ptr0]
  obtain ⟨s10,e4⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
  obtain ⟨H10,v10,r10⟩ := step4 H4 e4
  obtain ⟨s13,e10⟩ : ∃ t, t = step op10 s10 := ⟨_,rfl⟩

  have size : s10.regs.get .rax = addr a.size := by rw [r10 _ (by decide),v4]
  have room : s10.regs.get .r9 = addr 4096 := v10
  obtain ⟨H13,r13,_,flag⟩ := compare10 H10 e10 (by decide : 4096 < 2^64) (by omega : a.size < 2^64) room size
  obtain ⟨s15,e13⟩ : ∃ t, t = step op13 s13 := ⟨_,rfl⟩

  obtain ⟨H15,r15⟩ := jump (j := 88) H13.self (by rw [H13.memory];exact code : bytesLoaded (imageBytes a.preset) e.base s13.mem)
    .be 73 e13 _ flag (by decide) (by unfold length;decide)
  rw [H13.memory] at H15
  have path : s15.regs.get .r8 = addr a.path := by rw [r15,r13,r10 _ (by decide),r4 _ (by decide),line]
  unfold trace accesses
  by_cases big : 4096 ≤ a.size
  · simp only [ite_eq_left big] at H15 ⊢
    have a15 := overflow he ha H15 path (by unfold width;omega)
    have a13 := prepend ha H13 (by rw [H13.memory];exact code) (enc13 p).1 (enc13 p).2 e13 rfl rfl rfl (items := []) rfl a15
    have a10 := prepend ha H10 (by rw [H10.memory];exact code) (enc10 p).1 (enc10 p).2 e10 rfl rfl rfl (items := []) rfl a13
    have a4 := prepend ha H4 (by rw [H4.memory];exact code) (enc4 p).1 (enc4 p).2 e4 rfl rfl rfl (items := []) rfl a10
    have a0 := prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a4
    exact a0

  simp only [ite_eq_right big] at H15 ⊢
  have a15 := suffix he ha H15 (by rw [r15, r13, r10 _ (by decide), r4 _ (by decide), bytes])
    (by rw [r15, r13, r10 _ (by decide), r4 _ (by decide), desc])
    (by rw [r15, r13, r10 _ (by decide), r4 _ (by decide), name])
    (by rw [r15, r13, r10 _ (by decide), r4 _ (by decide), more])

    path (by rw [r15,r13,size]) (by rw [r15,r13,room]) big
  have a13 := prepend ha H13 (by rw [H13.memory];exact code) (enc13 p).1 (enc13 p).2 e13 rfl rfl rfl (items := []) rfl a15
  have a10 := prepend ha H10 (by rw [H10.memory];exact code) (enc10 p).1 (enc10 p).2 e10 rfl rfl rfl (items := []) rfl a13
  have a4 := prepend ha H4 (by rw [H4.memory];exact code) (enc4 p).1 (enc4 p).2 e4 rfl rfl rfl (items := []) rfl a10
  have a0 := prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a4
  exact a0
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

private theorem loopAllowed {m : Memory} {a : Args} (e : Env) (he : Entry m a) (n left : Nat)
    (le : n+left = count a) : ∀ x ∈ loopData e a n left, Allowed e a x := by

  induction left generalizing n with
  | zero => exact fun _ hx => .inl (List.mem_singleton.mp hx)
  | succ j ih =>
    have b := bounds he
    have hi : n < count a := by omega

    have hw : Allowed e a ⟨true,addr (dst a+n),1⟩ := by
      right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact Or.inr (inRange (by omega) hi)
    intro x hx
    rw [loopData,prepareData] at hx
    split at hx
    · exact (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ hw) (ih (n+1) (by omega) x)
    next ne =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · right
        intro k hk
        change k < 1 at hk
        rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
        exact permissionAt he hi ne
      · exact hw
      · exact ih (n+1) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have read (i : Nat) (h : i+8 ≤ 16) : Access a false (addr (a.slice+i)) :=
    fun _ hj => Or.inl (cwWithin he.sliceFit h hj)
  have store : Access a true (addr a.path) :=
    fun _ hj => Or.inl (cwWithin (show Fits a.path 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj)

  have more (i : Nat) (h : i+8 ≤ 16) : Access a false (addr (a.more + i)) :=
    fun _ hj => Or.inr (Or.inl (cwWithin he.moreFit h hj))
  have fail : ∀ x ∈ failData e a, Allowed e a x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inr store
    · exact .inl (List.mem_singleton.mp hx)
  intro x hx
  rw [accesses] at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact .inr (read 8 (by decide))
  split at hx
  · exact fail x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact .inr (more 8 (by decide))
  unfold tailData at hx
  split at hx
  · exact fail x hx
  simp only [extraData,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact .inr store
  · exact .inr (read 0 (by decide))
  · exact .inr (more 0 (by decide))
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
  rcases allowed e m a he x hraw with rfl|ok
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact ok j j8

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (a : Args) (n j : Nat) :
    (loopPath e a n j).length ≤ 2 + 10*j := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [loopPath,preparePath]
    have := ih (n+1)
    split <;> simp only [List.length_cons] <;> omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor

  · unfold trace tailPath extraPath stepBound failPath
    have := pathSize e a 0 (count a)
    split <;> try split
    all_goals simp only [exitPath,List.length_nil,List.length_cons] <;> omega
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



  have same (z j : Nat) : loopPath e₁ a z j = loopPath e₂ a z j := by
    induction j generalizing z with
    | zero => simp only [loopPath,exitPath,hp.1]
    | succ i ih => rw [loopPath,loopPath,ih];simp only [preparePath,hp.1]
  have data (z j : Nat) : loopData e₁ a z j = loopData e₂ a z j := by
    induction j generalizing z with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,tailPath,tailData,failPath,failData,extraPath,extraData,exitPath,returnData,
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

abbrev ControlTrace : Prop := Lantern.Reference.AppPath.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x30000, 0x20038, 0x30010, 0x40000, 0, 0, 0, 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.bytes)).set .rsi (addr args.slice)).set .rdx (addr args.name)).set .rcx (addr args.more)).set .r8 (addr args.path)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 99 from rfl]; bv_omega

      · change ¬(Within 0x30000 16 p ∨ Within 0x30010 16 p ∨ Within 0x20038 0 p ∨ Within 0x20038 0 p)
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p ∨ Within 0x40008 1 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p ∨ Within 0x40008 1 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 99 from rfl];bv_omega

end Lantern.X86_64.AppPath
