import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.NodeSubscriptions.Program
namespace Lantern.X86_64.NodeSubscriptions

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSubscriptions Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]



def loopPath (e : Env) : Nat → Log
  | 0 => (e.base+addr 29,op29) :: (e.base+addr 32,op32) :: (e.base+addr 35,op35) :: exitPath e 38
  | i+1 => (e.base+addr 10,op10) :: (e.base+addr 14,op14) :: (e.base+addr 18,op18) ::
    (e.base+addr 21,op21) :: (e.base+addr 24,op24) :: (e.base+addr 27,op27) :: loopPath e i

def loopData (e : Env) (a : Args) : Nat → List DataAccess
  | 0 => ⟨false,addr a.mask,8⟩ :: ⟨true,addr a.mask,8⟩ :: returnData e
  | i+1 => ⟨false,addr (atIndex a i),8⟩ :: loopData e a i

def trace (e : Env) (_ : Memory) (a : Args) :=
  (e.base+addr 0,op0) :: (e.base+addr 3,op3) :: (e.base+addr 5,op5 a.version) :: loopPath e (width a.version)

def accesses (e : Env) (_ : Memory) (a : Args) :=
  (⟨false,addr a.time,8⟩ : DataAccess) :: loopData e a (width a.version)

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {k : Nat} (h : At e s k s.mem) (code : bytesLoaded (imageBytes a.version) e.base s.mem)
    (op : Enc a.version k zeroStatus) (ret : Enc a.version (k+2) returnInstr)
    (ok : Post m a 0 s.mem.read) : Runs e m a s (exitPath e k) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨H,v,_⟩ := i66Write h ht
  have tail := done he ha _ ret.1 ret.2 t H code (by rw [v];exact ok)
  exact prepend ha h code op.1 op.2 ht rfl rfl rfl (items := []) rfl tail

private theorem jump {e : Env} {s t : Cpu} {i j : Nat} {p : Variant}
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


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (op10) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx
        (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult]

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op10) s) :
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


private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .r9 = addr v ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .r9 (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read29 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 29 mem) (hb : b = step (op29) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 32 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op29) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op29,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read14 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 14 mem) (hb : b = step (op14) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + s.regs.get .rcx * 8 = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 18 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op14) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .rcx * 8))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op14,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s8.toVal = 8 from rfl,BitVec.mul_comm]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem compareWrite {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op18 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    b.flags.cf = decide (s.regs.get .r9 < s.regs.get .r8) := by
  have hh : step op18 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r8) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand]
  rw [hb,hh]


  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,BitVec.lt_def]

private theorem op24Step {s : Cpu} (h : s.ms = none) :
    X86.step op24 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


private theorem step24 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op24 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .ne b.flags = decide (s.regs.get .rcx ≠ 0#64) := by
  rw [hb,op24Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp


private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step op35 s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op35,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q]


private theorem loadCount {e : Env} {s b : Cpu} {mem : Mem} {p : Variant}
    (h : At e s 5 mem) (hb : b = step (op5 p) s) :
    At e b 10 mem ∧ b.regs.get .rcx = addr (width p) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  have eq : b = (s.setReg .d .rcx (Value.trunc .d (addr (width p)))).setRip (s.rip + 5) := by
    simp [hb,step,op5,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand]
  rw [eq]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem adcWrite {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 21 mem) (hb : b = step op21 s) :
    At e b 24 mem ∧ b.regs.get .rax = s.regs.get .rax + s.regs.get .rax +
      (if s.flags.cf then 1#64 else 0#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  let x := s.regs.get .rax
  have eq : b = ((s.setFlags (Flags.adc .q x x s.flags.cf s.flags)).setReg .q .rax
      (Flags.adcResult .q x x s.flags.cf)).setRip (s.rip + 3) := by
    simp [hb,step,op21,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,getReg_q,x,trunc_q]
  rw [eq]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · change Flags.adcResult .q x x s.flags.cf = _
    rw [Flags.adcResult,trunc_q]
    cases s.flags.cf <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem orWrite {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 32 mem) (hb : b = step op32 s) :
    At e b 35 mem ∧ b.regs.get .rax = s.regs.get .rax ||| s.regs.get .r8 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  let x := s.regs.get .rax ||| s.regs.get .r8
  have eq : b = ((s.undefBit.2.setFlags (Flags.logic .q x s.undefBit.1 s.flags)).setReg .q .rax
      x).setRip (s.rip + 3) := by
    simp [hb,step,op32,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,getReg_q,x,trunc_q]
  rw [eq]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private structure Ready (e : Env) (m : Memory) (a : Args) (i j : Nat) (s : Cpu) : Prop where
  atPC : At e s (if i ≠ 0 then 10 else 29) e.cpu.mem
  source : s.regs.get .rdi = addr a.expiry
  mask : s.regs.get .rdx = addr a.mask
  cnt : s.regs.get .rcx = addr i
  time : s.regs.get .r9 = word m a.time
  acc : s.regs.get .rax = flags m a i j

private theorem close {e : Env} {m : Memory} {a : Args} {s29 : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : Ready e m a 0 (width a.version) s29) :
    Runs e m a s29 (loopPath e 0) (loopData e a 0) := by
  let p := a.version
  have H29 : At e s29 29 e.cpu.mem := h.atPC
  have code : bytesLoaded (imageBytes a.version) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  obtain ⟨s32,e29⟩ : ∃ s, s = step op29 s29 := ⟨_,rfl⟩
  obtain ⟨H32,v32,r32⟩ := read29 H29 e29 a.mask (u64At m a.mask) (by rw [h.mask];exact BitVec.add_zero _)
    he.maskFit (by rw [mem])
  have acc29 : accessOf op29 s29 = [⟨false,addr a.mask,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op29,readAt,Ea.addr,Ea.offset,h.mask]
  obtain ⟨s35,e32⟩ : ∃ s, s = step op32 s32 := ⟨_,rfl⟩
  obtain ⟨H35,v35,r35⟩ := orWrite H32 e32
  have loc : s35.regs.get .rdx = addr a.mask := by rw [r35 _ (by decide),r32 _ (by decide),h.mask]
  have val : s35.regs.get .rax = addr (ref m a) := by
    rw [v35,r32 _ (by decide),h.acc,v32,← word_eq,value]
  obtain ⟨s38,e35⟩ : ∃ s, s = step op35 s35 := ⟨_,rfl⟩
  let buf := e.cpu.mem.writeSize .q (addr a.mask) (addr (ref m a))
  have H38 : At e s38 38 buf := by
    rw [e35,wordStep H35.live,loc,val]
    refine ⟨H35.live,by rw [Cpu.setRip_rip,H35.pc,BitVec.add_assoc];rfl,?_,H35.regs,H35.direction,H35.fp⟩
    change s35.mem.writeSize _ _ _ = _
    rw [H35.memory]
  have r38 : s38.regs = s35.regs := by rw [e35,wordStep H35.live];rfl
  have acc35 : accessOf op35 s35 = [⟨true,addr a.mask,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op35,storeAt,Ea.addr,Ea.offset,loc]

  obtain ⟨img,w⟩ := writeWord ha code a.mask (ref m a) he.maskFit (Lantern.Reference.NodeSubscriptions.small m a) (fun _ hp => hp)
  rw [mem] at w
  have post : Post m a 0 s38.mem.read := by
    rw [H38.memory]
    exact ⟨⟨rfl,w.holds⟩,w.frame⟩
  have a38 := finish he ha H38.self (by rw [H38.memory];exact img) (enc38 p) (enc40 p) post
  have a35 := prepend ha H35 (by rw [H35.memory];exact code) (enc35 p).1 (enc35 p).2 e35 rfl rfl rfl acc35 a38
  have a32 := prepend ha H32 (by rw [H32.memory];exact code) (enc32 p).1 (enc32 p).2 e32 rfl rfl rfl (items := []) rfl a35
  exact prepend ha H29 (by rw [H29.memory];exact code) (enc29 p).1 (enc29 p).2 e29 rfl rfl rfl acc29 a32

private theorem loop {e : Env} {m : Memory} {a : Args} {s10 : Cpu} {i j : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : Ready e m a i j s10) (len : i+j = width a.version) :
    Runs e m a s10 (loopPath e i) (loopData e a i) := by
  induction i generalizing s10 j with
  | zero =>
    rw [Nat.zero_add] at len
    subst j
    exact close he ha h
  | succ i ih =>
    let p := a.version
    have H10 : At e s10 10 e.cpu.mem := h.atPC
    have code : bytesLoaded (imageBytes a.version) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    have mem : e.cpu.mem.read = m := funext ha.2.memory
    have hi : i < width a.version := by omega
    obtain ⟨s14,e10⟩ : ∃ s, s = step op10 s10 := ⟨_,rfl⟩
    obtain ⟨H14,v14,_,r14⟩ := decCountWrite H10 e10
    have cnt : s14.regs.get .rcx = addr i := by
      rw [v14,h.cnt,show addr (i+1) = addr i + addr 1 from BitVec.ofNat_add ..]
      exact BitVec.add_sub_cancel _ 1
    have loc : s14.regs.get .rdi + s14.regs.get .rcx * 8 = addr (atIndex a i) := by
      rw [r14 _ (by decide),h.source,cnt,show (8 : Val) = addr 8 from rfl,
        ← BitVec.ofNat_mul,Nat.mul_comm i 8,← BitVec.ofNat_add];rfl
    obtain ⟨s18,e14⟩ : ∃ s, s = step op14 s14 := ⟨_,rfl⟩
    obtain ⟨H18,v18,r18⟩ := read14 H14 e14 (atIndex a i) (u64At m (atIndex a i)) loc (fits he hi) (by rw [mem])
    have acc14 : accessOf op14 s14 = [⟨false,addr (atIndex a i),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,op14,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,← loc,BitVec.mul_comm]
    obtain ⟨s21,e18⟩ : ∃ s, s = step op18 s18 := ⟨_,rfl⟩
    obtain ⟨H21,r21,cf⟩ := compareWrite H18 e18
    obtain ⟨s24,e21⟩ : ∃ s, s = step op21 s21 := ⟨_,rfl⟩
    obtain ⟨H24,v24,r24⟩ := adcWrite H21 e21
    obtain ⟨s27,e24⟩ : ∃ s, s = step op24 s24 := ⟨_,rfl⟩
    obtain ⟨H27,r27,cc⟩ := step24 H24 e24
    have C : s24.regs.get .rcx = addr i := by rw [r24 _ (by decide),r21,r18 _ (by decide),cnt]
    have nz : Cc.eval .ne s27.flags = decide (i ≠ 0) := by
      have eq : addr i = 0#64 ↔ i = 0 := by
        have := limits a.version
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
        rfl
      simp only [cc,C,ne_eq,eq]
    obtain ⟨last,e27⟩ : ∃ s, s = step op27 s27 := ⟨_,rfl⟩
    obtain ⟨Hend,r⟩ := jump (j := 10) H27.self (by rw [H27.memory];exact code) .ne (-19) e27 _ nz
      (by decide) (by unfold length;decide)
    rw [H27.memory] at Hend
    have next : Ready e m a i (j+1) last := by
      refine ⟨Hend,?_,?_,?_,?_,?_⟩
      · rw [r,r27,r24 _ (by decide),r21,r18 _ (by decide),r14 _ (by decide),h.source]
      · rw [r,r27,r24 _ (by decide),r21,r18 _ (by decide),r14 _ (by decide),h.mask]
      · rw [r,r27,C]
      · rw [r,r27,r24 _ (by decide),r21,r18 _ (by decide),r14 _ (by decide),h.time]
      · rw [r,r27,v24,cf,r21,r18 _ (by decide),r14 _ (by decide),h.acc,v18,
          r18 _ (by decide),r14 _ (by decide),h.time,← word_eq]
        rfl
    have tail := ih next (by omega)
    have a27 := prepend ha H27 (by rw [H27.memory];exact code) (enc27 p).1 (enc27 p).2 e27 rfl rfl rfl (items := []) rfl tail
    have a24 := prepend ha H24 (by rw [H24.memory];exact code) (enc24 p).1 (enc24 p).2 e24 rfl rfl rfl (items := []) rfl a27
    have a21 := prepend ha H21 (by rw [H21.memory];exact code) (enc21 p).1 (enc21 p).2 e21 rfl rfl rfl (items := []) rfl a24
    have a18 := prepend ha H18 (by rw [H18.memory];exact code) (enc18 p).1 (enc18 p).2 e18 rfl rfl rfl (items := []) rfl a21
    have a14 := prepend ha H14 (by rw [H14.memory];exact code) (enc14 p).1 (enc14 p).2 e14 rfl rfl rfl acc14 a18
    exact prepend ha H10 (by rw [H10.memory];exact code) (enc10 p).1 (enc10 p).2 e10 rfl rfl rfl (items := []) rfl a14

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.version) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.version

  have bytes : e.cpu.regs.get .rdi = addr a.expiry := ha.2.argValues 0 (by simp [argsList])
  have desc : e.cpu.regs.get .rsi = addr a.time := ha.2.argValues 1 (by simp [argsList])
  have line : e.cpu.regs.get .rdx = addr a.mask := ha.2.argValues 2 (by simp [argsList])

  obtain ⟨s3,e0⟩ : ∃ s, s = step op0 e.cpu := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.time (u64At m a.time) (by rw [desc];exact BitVec.add_zero _)
    he.timeFit (by rw [mem])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr a.time,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,desc]
  obtain ⟨s5,e3⟩ : ∃ s, s = step op3 s3 := ⟨_,rfl⟩
  obtain ⟨H5,v5,r5⟩ := i66Write H3 e3
  obtain ⟨s10,e5⟩ : ∃ s, s = step (op5 p) s5 := ⟨_,rfl⟩
  obtain ⟨H10,v10,r10⟩ := loadCount H5 e5
  have ready : Ready e m a (width a.version) 0 s10 := by
    refine ⟨?_,?_,?_,v10,?_,?_⟩
    · rw [ite_eq_left (Nat.ne_of_gt (limits a.version).1)];exact H10
    · rw [r10 _ (by decide),r5 _ (by decide),r3 _ (by decide),bytes]
    · rw [r10 _ (by decide),r5 _ (by decide),r3 _ (by decide),line]
    · rw [r10 _ (by decide),r5 _ (by decide),v3,word_eq]
    · rw [r10 _ (by decide),v5];rfl
  have tail := loop he ha ready rfl
  have a5 := prepend ha H5 (by rw [H5.memory];exact code) (enc5 p).1 (enc5 p).2 e5 rfl rfl rfl (items := []) rfl tail
  have a3 := prepend ha H3 (by rw [H3.memory];exact code) (enc3 p).1 (enc3 p).2 e3 rfl rfl rfl (items := []) rfl a5
  exact prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a3

private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by

  have loopOk (i : Nat) (hi : i ≤ width a.version) : ∀ x ∈ loopData e a i, Allowed e a x := by
    induction i with
    | zero =>
      intro x hx
      simp only [loopData,returnData,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact .inr (fun _ hj => Or.inr (Or.inr (inside he.maskFit hj)))
      · exact .inr (fun _ hj => inside he.maskFit hj)
      · exact .inl rfl
    | succ i ih =>
      intro x hx
      rw [loopData,List.mem_cons] at hx
      rcases hx with rfl|hx
      · have lt : i < width a.version := hi
        exact .inr (fun _ hj => allow lt (inside (fits he lt) hj))
      · exact ih (by omega) _ hx
  intro x hx
  rw [accesses,List.mem_cons] at hx
  rcases hx with rfl|hx
  · exact .inr (fun _ hj => Or.inl (inside he.timeFit hj))
  · exact loopOk _ (Nat.le_refl _) _ hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.version) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 5 + 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loopPath]
    simp only [List.length_cons,ih]
    omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · unfold trace stepBound

    simp only [pathSize,List.length_cons]; omega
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
    | succ i ih => rw [loopPath,loopPath,ih];simp only [hp.1]
  have data (j : Nat) : loopData e₁ a j = loopData e₂ a j := by
    induction j with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,exitPath,returnData,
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeSubscriptions.ControlTrace machine controlExecution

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
theorem nonVacuity0 : ∃ e m a, Lantern.Reference.NodeSubnetsWant.spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.attestation, 0x20038, 0x30000, 0x40000⟩
  let mem : Mem := { bytes := (0x30000,128)::(mkCodeMem base (imageBytes .attestation)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.expiry)).set .rsi (addr args.time)).set .rdx (addr args.mask)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .attestation).size, fetchAt (imageBytes .attestation) (instrAt .attestation) base, bytesLoaded (imageBytes .attestation) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .attestation) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ⟨ent,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .attestation).size)
        rw [bodySize,show length .attestation = 41 from rfl]; bv_omega

      · change ¬(Within 0x30000 8 p ∨ Within 0x20038 512 p ∨ Within 0x40000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .attestation).size)
      unfold Within at hp
      rw [bodySize,show length .attestation = 41 from rfl];bv_omega

theorem nonVacuity1 : ∃ e m a, Lantern.Reference.NodeSyncnetsWant.spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.sync, 0x20038, 0x30000, 0x40000⟩
  let mem : Mem := { bytes := (0x30000,128)::(mkCodeMem base (imageBytes .sync)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.expiry)).set .rsi (addr args.time)).set .rdx (addr args.mask)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .sync).size, fetchAt (imageBytes .sync) (instrAt .sync) base, bytesLoaded (imageBytes .sync) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .sync) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ⟨ent,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .sync).size)
        rw [bodySize,show length .sync = 41 from rfl]; bv_omega

      · change ¬(Within 0x30000 8 p ∨ Within 0x20038 32 p ∨ Within 0x40000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .sync).size)
      unfold Within at hp
      rw [bodySize,show length .sync = 41 from rfl];bv_omega

end Lantern.X86_64.NodeSubscriptions
