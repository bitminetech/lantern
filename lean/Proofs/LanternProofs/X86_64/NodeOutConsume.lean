import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.NodeOutConsume.Program
namespace Lantern.X86_64.NodeOutConsume

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeOutConsume Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def rowPath (e : Env) (l : Log) :=
  (e.base+addr 52,op45) ::
  (e.base+addr 55,op48) ::
  (e.base+addr 58,op51) ::
  (e.base+addr 62,op55) ::
  (e.base+addr 66,decrement) ::
  (e.base+addr 70,back) ::
  l

def rowData (a : Args) (n : Nat) (l : List DataAccess) :=
  ⟨false,addr (src a+n),1⟩ :: ⟨true,addr (dst a+n),1⟩ :: l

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


private theorem upSrcStep {s : Cpu} (h : s.ms = none) :
    X86.step (op51) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi
        (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op51) s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + 1 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upDstStep {s : Cpu} (h : s.ms = none) :
    X86.step (op55) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdx) 1 s.flags)).setReg .q .rdx
        (s.regs.get .rdx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op55) s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = s.regs.get .rdx + 1 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,upDstStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (decrement) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) (1) s.flags)).setReg .q .rax
        (s.regs.get .rax - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decrement,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (decrement) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax - (1) ∧ Cc.eval .ne b.flags = decide (s.regs.get .rax ≠ 1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,decCountStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g hg _ _ _ _ _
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


private theorem op45Step {s : Cpu} (h : s.ms = none) :
    X86.step op45 s =
      (s.setReg .q .rcx ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rcx { base := some .rdi } 3 rfl
  rw [op45,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]


private theorem op48Step {s : Cpu} (h : s.ms = none) :
    X86.step op48 s = (s.writeMem .b (s.regs.get .rdx + 8#64)
      (s.getReg .b .rcx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem] <;> rfl

private structure Ready (e : Env) (m : Memory) (a : Args) (n left : Nat) (s : Cpu) : Prop where
  atPC : At e s 52 s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  srcPtr : s.regs.get .rdi = addr (src a+n)
  ptr : s.regs.get .rdx = addr (lenPtr a+n)
  counter : s.regs.get .rax = addr left
  done : Progress m a s.mem.read n

private theorem copyByte {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n left : Nat} (h : Ready e m a n left s) (hi : n < count a) :
    ∃ b, At e b 58 b.mem ∧ bytesLoaded (imageBytes a.preset) e.base b.mem ∧
      b.regs.get .rdi = addr (src a+n) ∧ b.regs.get .rdx = addr (lenPtr a+n) ∧
      b.regs.get .rax = addr left ∧ Progress m a b.mem.read (n+1) ∧
      ∀ l acc, Runs e m a b l acc →
        Runs e m a s ((e.base+addr 52,op45)::(e.base+addr 55,op48)::l) (rowData a n acc) := by
  have H := h.atPC
  obtain ⟨v,hv⟩ : ∃ v, v = step op45 s := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step op48 v := ⟨_,rfl⟩
  have V : At e v 55 s.mem := by
    rw [hv,op45Step H.live]
    refine h.atPC.same (len := 3) H.live rfl rfl ?_ rfl rfl
    intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have B : At e b 58 b.mem := by
    rw [hb,op48Step V.live]
    exact ⟨V.live,by rw [Cpu.setRip_rip,V.pc,BitVec.add_assoc];rfl,rfl,V.regs,V.direction,V.fp⟩
  have ptr : v.regs.get .rdx + 8#64 = addr (dst a+n) := by
    have eq : v.regs.get .rdx = s.regs.get .rdx := by rw [hv,op45Step H.live];rfl
    rw [eq,h.ptr,show 8#64 = addr 8 from rfl,← BitVec.ofNat_add,
      show lenPtr a+n+8 = dst a+n by unfold dst;omega]
  have value : v.regs.get .rcx = (s.mem.read (addr (src a+n))).setWidth 64 := by
    rw [hv,op45Step H.live,h.srcPtr];rfl
  have bm : b.mem = s.mem.writeSize .b (addr (dst a+n)) ((s.mem.read (addr (src a+n))).setWidth 64) := by
    rw [hb,op48Step V.live,ptr]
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
  refine ⟨b,B,img,?_,?_,?_,done,?_⟩
  · rw [hb,op48Step V.live,hv,op45Step H.live];exact h.srcPtr
  · rw [hb,op48Step V.live,hv,op45Step H.live];exact h.ptr
  · rw [hb,op48Step V.live,hv,op45Step H.live];exact h.counter
  intro l acc rest
  have rd : accessOf op45 s = [⟨false,addr (src a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op45,Ea.addr,Ea.offset,h.srcPtr]
  have wr : accessOf op48 v = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op48,Ea.addr,Ea.offset,ptr]
  have code : bytesLoaded (imageBytes a.preset) e.base v.mem := V.memory.symm ▸ h.bytes
  have t := prepend ha V code (enc55 _).1 (enc55 _).2 hb rfl rfl rfl wr rest
  exact prepend ha H h.bytes (enc52 _).1 (enc52 _).2 hv rfl rfl rfl rd t
private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : Cpu} {n left : Nat}
    (h0 : Ready e m a n (left+1) s0) (le : n+(left+1) = count a) :
    Runs e m a s0 (loopPath e (left+1)) (loopData e a n (left+1)) := by
  suffices step : ∀ left n s0, Ready e m a n (left+1) s0 → n+(left+1) = count a →
      (∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b →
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

  obtain ⟨c,hc,code0,source,ptr,cnt0,done,pre⟩ := copyByte he ha h0 hi
  apply pre
  let p := a.preset
  obtain ⟨b,eb⟩ : ∃ b, b = step op51 c := ⟨_,rfl⟩
  obtain ⟨hb,vb,sb⟩ := upSrcWrite hc eb
  obtain ⟨d,ed⟩ : ∃ d, d = step op55 b := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := upDstWrite hb ed
  obtain ⟨f,ef⟩ : ∃ f, f = step decrement d := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hd ef
  have cnt : d.regs.get .rax = addr (left+1) := by rw [sd _ (by decide),sb _ (by decide),cnt0]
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
  have code (v : Cpu) (eq : v.mem = c.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ code0
  have H : At e f 70 f.mem := hf.self
  obtain ⟨hg,sg⟩ := jump (j := 52) H (code f hf.memory) .ne (-20) eg _ neq
    (by decide) (by unfold length;decide)
  have mem : g.mem = c.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e left) (loopData e a (n+1) left) by
    have a3 := prepend ha hf (code f hf.memory) (enc70 p).1 (enc70 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (enc66 p).1 (enc66 p).2 ef rfl rfl rfl (items := []) rfl a3

    have a1 := prepend ha hb (code b hb.memory) (enc62 p).1 (enc62 p).2 ed rfl rfl rfl (items := []) rfl a2
    exact prepend ha hc code0 (enc58 p).1 (enc58 p).2 eb rfl rfl rfl (items := []) rfl a1
  have cp := done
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
    · rw [sg,sf _ (by decide),sd _ (by decide),vb,source,show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
    · rw [sg,sf _ (by decide),vd,sb _ (by decide),ptr,show (1 : Val) = addr 1 from rfl,← BitVec.ofNat_add]
      simp only [Nat.add_assoc]
    · rw [sg,vf,cnt]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1
private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (pre0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (pre0) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read3 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 3 mem) (hb : b = step (pre3) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 7 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (pre3) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre3,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem subtract {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre34 s) :
    At e b (k+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - s.regs.get .r8) ∧
      Cc.eval .e b.flags = decide (s.regs.get .rax = s.regs.get .r8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step pre34 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setReg .q .rax (s.regs.get .rax - s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
      Flags.subResult,trunc_q,Cpu.setReg]
    apply Bool.eq_iff_iff.mpr
    simp <;> bv_omega
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step pre37 s = (s.writeMem .q (s.regs.get .rdi + addr 16) (s.regs.get .rax)).setRip (s.rip+4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre37,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl


private theorem addressDst {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre43 s) :
    At e b (k+4) mem ∧ b.regs.get .rdx = s.regs.get .rdi + addr 16 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step pre43 s = (s.setReg .q .rdx (s.regs.get .rdi + addr 16)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Ea.addr,Ea.offset,Cpu.readOperand,Cpu.writeOperand,trunc_q] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem addressSrc {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre47 s) :
    At e b (k+5) mem ∧ b.regs.get .rdi = s.regs.get .rdi + s.regs.get .r8 + addr 24 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step pre47 s =
      (s.setReg .q .rdi (s.regs.get .rdi + s.regs.get .r8 + addr 24)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Ea.addr,Ea.offset,Cpu.readOperand,Cpu.writeOperand,trunc_q,Scale.toVal] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def extraPath (e : Env) (a : Args) : Log :=
  if count a = 0 then exitPath e 72 else
    (e.base+addr 43,pre43) :: (e.base+addr 47,pre47) :: loopPath e (count a)

def extraData (e : Env) (a : Args) :=
  if count a = 0 then returnData e else loopData e a 0 (count a)

def compactPath (e : Env) (a : Args) : Log :=
  (e.base+addr 34,pre34) :: (e.base+addr 37,pre37) :: (e.base+addr 41,pre41) :: extraPath e a

def compactData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (lenPtr a),8⟩ :: extraData e a

private theorem compact {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {u : Cpu} (H : At e u 34 e.cpu.mem) (base : u.regs.get .rdi = addr a.list)
    (size : u.regs.get .rax = addr a.size) (drop : u.regs.get .r8 = addr (cut a)) :
    Runs e m a u (compactPath e a) (compactData e a) := by
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let p := a.preset
  have bd := bounds he
  obtain ⟨y,ey⟩ : ∃ s, s = step pre34 u := ⟨_,rfl⟩
  obtain ⟨hy,vy,fl,ry⟩ := subtract H ey
  have val : y.regs.get .rax = addr (count a) := by
    rw [vy,size,drop,BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,count,Nat.sub_add_cancel (stop he)]
  have loc : y.regs.get .rdi + addr 16 = addr (lenPtr a) := by
    rw [ry _ (by decide),base,← BitVec.ofNat_add];rfl
  let buf := e.cpu.mem.writeSize .q (addr (lenPtr a)) (addr (count a))
  obtain ⟨v,ev⟩ : ∃ s, s = step pre37 y := ⟨_,rfl⟩
  have hv : At e v 41 buf := by
    rw [ev,wordStep hy.live,loc,val]
    refine ⟨hy.live,by rw [Cpu.setRip_rip,hy.pc,BitVec.add_assoc];rfl,?_,hy.regs,hy.direction,hy.fp⟩
    change y.mem.writeSize _ _ _ = _
    rw [hy.memory]
  have rv : v.regs = y.regs := by rw [ev,wordStep hy.live];rfl
  have acc : accessOf pre37 y = [⟨true,addr (lenPtr a),8⟩] := by
    simp only [accessOf,dataAccesses,operandAccess,pre37,storeAt,Ea.addr,Ea.offset]
    simp [← loc] <;> rfl
  obtain ⟨img,w⟩ := writeWord ha code (lenPtr a) (count a) (by unfold Fits;omega)
    (by omega) (fun _ hp => .inl hp)
  have flag : Cc.eval .e v.flags = decide (count a = 0) := by
    rw [show v.flags = y.flags by rw [ev,wordStep hy.live];rfl,fl,size,drop]
    have eq : addr a.size = addr (cut a) ↔ count a = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      unfold count;omega
    simp only [eq]
  obtain ⟨x,ex⟩ : ∃ s, s = step pre41 v := ⟨_,rfl⟩
  obtain ⟨hx,rx⟩ := jump (j := 72) (p := p) hv.self (by rw [hv.memory];exact img)
    .e 29 ex (count a = 0) flag (by decide) (by unfold length;decide)
  rw [hv.memory] at hx
  suffices run : Runs e m a x (extraPath e a) (extraData e a) by
    have j := prepend ha hv (by rw [hv.memory];exact img) (enc41 p).1 (enc41 p).2 ex rfl rfl rfl (items := []) rfl run
    have z := prepend ha hy (by rw [hy.memory];exact code) (enc37 p).1 (enc37 p).2 ev rfl rfl rfl acc j
    exact prepend ha H (by rw [H.memory];exact code) (enc34 p).1 (enc34 p).2 ey rfl rfl rfl (items := []) rfl z
  split at hx
  next hz =>
    simp only [extraPath,extraData,ite_eq_left hz]
    apply finish he ha hx.self (by rw [hx.memory];exact img) (enc72 p) (enc74 p)
    rw [hx.memory];apply after he;rw [hz,← mem];exact start w
  next nz =>
    simp only [extraPath,extraData,ite_eq_right nz]
    obtain ⟨y1,e1⟩ : ∃ s, s = step pre43 x := ⟨_,rfl⟩
    obtain ⟨h1,v1,r1⟩ := addressDst hx e1
    obtain ⟨y2,e2⟩ : ∃ s, s = step pre47 y1 := ⟨_,rfl⟩
    obtain ⟨h2,v2,r2⟩ := addressSrc h1 e2
    have ready : Ready e m a 0 (count a) y2 := by
      refine ⟨h2.self,by rw [h2.memory];exact img,?_,?_,?_,?_⟩
      · rw [v2,r1 _ (by decide),r1 _ (by decide),rx,rv,ry _ (by decide),ry _ (by decide),base,drop,
          ← BitVec.ofNat_add,← BitVec.ofNat_add]
        congr 1;unfold src dst lenPtr;omega
      · rw [r2 _ (by decide),v1,rx,rv,loc];rfl
      · rw [r2 _ (by decide),r1 _ (by decide),rx,rv,val]
      · rw [h2.memory,← mem];exact start w
    have run : Runs e m a y2 (loopPath e (count a)) (loopData e a 0 (count a)) := by
      obtain ⟨j,eq⟩ : ∃ j, count a = j+1 := ⟨count a-1,by omega⟩
      rw [eq] at ready ⊢
      exact loop he ha ready (by omega)
    have z := prepend ha h1 (by rw [h1.memory];exact img) (enc47 p).1 (enc47 p).2 e2 rfl rfl rfl (items := []) rfl run
    exact prepend ha hx (by rw [hx.memory];exact img) (enc43 p).1 (enc43 p).2 e1 rfl rfl rfl (items := []) rfl z

private theorem pre10Step {s : Cpu} (h : s.ms = none) :
    X86.step pre10 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


private theorem testCount {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre10 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .e b.flags = decide (s.regs.get .rcx = 0#64) := by
  rw [hb,pre10Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

private theorem addSize {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre25 s) :
    At e b (k+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rdx) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step pre25 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdx) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rdx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem decEventsStep {s : Cpu} (h : s.ms = none) :
    X86.step (pre28) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx
        (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decEventsWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (pre28) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx - (1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,decEventsStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem clearIndex {e : Env} {s b : Cpu} (h : At e s 7 e.cpu.mem) (hb : b = step pre7 s) :
    At e b 10 e.cpu.mem ∧ b.regs.get .r8 = 0 ∧ ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,pre7,step_xor_reg_reg .d .r8 .r8 (len := 3) h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | contradiction
  · simp [Value.writeView,Value.trunc]
  · intro g hg
    cases g <;> first | rfl | contradiction

private theorem checkEnd {e : Env} {s b : Cpu} (h : At e s 15 e.cpu.mem) (hb : b = step pre15 s) :
    At e b 18 e.cpu.mem ∧ b.regs = s.regs ∧
      Cc.eval .e b.flags = decide (s.regs.get .r8 = s.regs.get .rax) := by
  have hh : step pre15 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q,Cpu.setReg]
  apply Bool.eq_iff_iff.mpr
  simp <;> bv_omega

private theorem readEvent {e : Env} {s b : Cpu} (h : At e s 20 e.cpu.mem) (hb : b = step pre20 s)
    (loc v : Nat) (ptr : s.regs.get .rdi + s.regs.get .r8 + addr 24 = addr loc)
    (hf : Fits loc 8) (val : u64At e.cpu.mem.read loc = v) :
    At e b 25 e.cpu.mem ∧ b.regs.get .rdx = addr v ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step pre20 s = (s.setReg .q .rdx (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .r8 + addr 24))).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At e.cpu.mem e.cpu.mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem again {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 32 e.cpu.mem) (ht : t = step pre32 s) :
    At e t 10 e.cpu.mem ∧ t.regs = s.regs := by
  have dest : s.rip + addr 2 + (-24) = e.base + addr 10 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-24)) = true := by
    rw [dest]
    exact ((loaded ha h).2 ⟨10,by rw [bodySize];unfold length;decide⟩).1
  have live : Live s := h.live
  rw [ht,pre32,step_jmp_rel (-24) live canon]
  refine ⟨⟨h.live,dest,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private def scanPath (e : Env) (a : Args) : Nat → Nat → Log
  | i,0 => (e.base+addr 10,pre10) :: (e.base+addr 13,pre13) ::
      (if a.requested ≤ i then compactPath e a else
        (e.base+addr 15,pre15) :: (e.base+addr 18,pre18) :: compactPath e a)
  | i,n+1 => (e.base+addr 10,pre10) :: (e.base+addr 13,pre13) ::
      (e.base+addr 15,pre15) :: (e.base+addr 18,pre18) ::
      (e.base+addr 20,pre20) :: (e.base+addr 25,pre25) ::
      (e.base+addr 28,pre28) :: (e.base+addr 32,pre32) :: scanPath e a (i+1) n

private def scanData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => compactData e a
  | i,n+1 => ⟨false,addr (dst a+a.offset i),8⟩ :: scanData e a (i+1) n

private structure Scanning (e : Env) (a : Args) (i k : Nat) (s : Cpu) : Prop where
  pc : At e s k e.cpu.mem
  base : s.regs.get .rdi = addr a.list
  size : s.regs.get .rax = addr a.size
  pos : s.regs.get .r8 = addr (a.offset i)
  left : s.regs.get .rcx = addr (a.requested-i)


private theorem advanceEvent {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {u : Cpu} {i : Nat} (h : Scanning e a i 20 u) (hi : i < a.events) (hr : i < a.requested) :
    ∃ v, Scanning e a (i+1) 10 v ∧ ∀ l d, Runs e m a v l d → Runs e m a u
      ((e.base+addr 20,pre20) :: (e.base+addr 25,pre25) ::
       (e.base+addr 28,pre28) :: (e.base+addr 32,pre32) :: l)
      (⟨false,addr (dst a+a.offset i),8⟩ :: d) := by
  let p := a.preset
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have b := bounds he
  obtain ⟨hf,_,eq⟩ := scan he hi
  have ptr : u.regs.get .rdi + u.regs.get .r8 + addr 24 = addr (dst a+a.offset i) := by
    rw [h.base,h.pos,← BitVec.ofNat_add,← BitVec.ofNat_add]
    congr 1;unfold dst lenPtr;omega
  let n := u64At m (dst a+a.offset i)
  obtain ⟨x,ex⟩ : ∃ t, t = step pre20 u := ⟨_,rfl⟩
  obtain ⟨hx,vx,rx⟩ := readEvent h.pc ex _ n ptr
    (by unfold Fits;unfold dst lenPtr at *;omega) (by rw [mem])
  have acc : accessOf pre20 u = [⟨false,addr (dst a+a.offset i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre20,Ea.addr,Ea.offset,Scale.toVal,← ptr]
  obtain ⟨y,ey⟩ : ∃ t, t = step pre25 x := ⟨_,rfl⟩
  obtain ⟨hy,vy,ry⟩ := addSize hx ey
  obtain ⟨z,ez⟩ : ∃ t, t = step pre28 y := ⟨_,rfl⟩
  obtain ⟨hz,vz,rz⟩ := decEventsWrite hy ez
  obtain ⟨v,ev⟩ : ∃ t, t = step pre32 z := ⟨_,rfl⟩
  obtain ⟨hv,rv⟩ := again ha hz ev
  refine ⟨v,⟨hv,?_,?_,?_,?_⟩,?_⟩
  · rw [rv,rz _ (by decide),ry _ (by decide),rx _ (by decide),h.base]
  · rw [rv,rz _ (by decide),ry _ (by decide),rx _ (by decide),h.size]
  · rw [rv,rz _ (by decide),vy,rx _ (by decide),h.pos,vx,← BitVec.ofNat_add]
    exact congrArg addr eq
  · rw [rv,vz,ry _ (by decide),rx _ (by decide),h.left]
    change addr (a.requested-i) - addr 1 = _
    rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,show a.requested-(i+1)+1 = a.requested-i by omega]
  · intro l d rest
    have z' := prepend ha hz (loaded ha hz) (enc32 p).1 (enc32 p).2 ev rfl rfl rfl (items := []) rfl rest
    have y' := prepend ha hy (loaded ha hy) (enc28 p).1 (enc28 p).2 ez rfl rfl rfl (items := []) rfl z'
    have x' := prepend ha hx (loaded ha hx) (enc25 p).1 (enc25 p).2 ey rfl rfl rfl (items := []) rfl y'
    exact prepend ha h.pc (loaded ha h.pc) (enc20 p).1 (enc20 p).2 ex rfl rfl rfl acc x'

private theorem scanRun {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {u : Cpu} (n i : Nat) (h : Scanning e a i 10 u) (le : i+n = steps a) :
    Runs e m a u (scanPath e a i n) (scanData e a i n) := by
  suffices step : ∀ n i u, Scanning e a i 10 u → i+n = steps a →
      (∀ j, n = j+1 → ∀ v, Scanning e a (i+1) 10 v →
        Runs e m a v (scanPath e a (i+1) j) (scanData e a (i+1) j)) →
      Runs e m a u (scanPath e a i n) (scanData e a i n) by
    induction n generalizing i u with
    | zero => exact step _ _ _ h le (by intros;omega)
    | succ j ih =>
      apply step _ _ _ h le
      intro k hk v hv
      rw [show k = j by omega]
      exact ih _ hv (by omega)
  intro n i u h le ih
  let p := a.preset
  obtain ⟨x,ex⟩ : ∃ t, t = X86.step pre10 u := ⟨_,rfl⟩
  obtain ⟨hx,rx,flag⟩ := testCount h.pc ex
  simp only [h.left,remaining he] at flag
  obtain ⟨y,ey⟩ : ∃ t, t = X86.step pre13 x := ⟨_,rfl⟩
  obtain ⟨hy,ry⟩ := jump (j := 34) hx.self (loaded ha hx) .e 19 ey (a.requested ≤ i)
    flag (by decide) (by unfold length;decide)
  rw [hx.memory] at hy
  have front (l : Log) (d : List DataAccess) (rest : Runs e m a y l d) :
      Runs e m a u ((e.base+addr 10,pre10)::(e.base+addr 13,pre13)::l) d :=
    prepend ha h.pc (loaded ha h.pc) (enc10 p).1 (enc10 p).2 ex rfl rfl rfl (items := []) rfl
      (prepend ha hx (loaded ha hx) (enc13 p).1 (enc13 p).2 ey rfl rfl rfl (items := []) rfl rest)
  by_cases hz : a.requested ≤ i
  · have eq : n = 0 := by unfold steps at le;omega
    subst n
    rw [scanPath,scanData,ite_eq_left hz]
    rw [ite_eq_left hz] at hy
    apply front
    apply compact he ha hy
    · rw [ry,rx,h.base]
    · rw [ry,rx,h.size]
    · rw [ry,rx,h.pos,show i = steps a by omega];rfl
  rw [ite_eq_right hz] at hy
  obtain ⟨z,ez⟩ : ∃ t, t = X86.step pre15 y := ⟨_,rfl⟩
  obtain ⟨hz',rz,flag2⟩ := checkEnd hy ez
  simp only [ry,rx,h.pos,h.size,boundary he (show i ≤ steps a by omega)] at flag2
  obtain ⟨v,ev⟩ : ∃ t, t = X86.step pre18 z := ⟨_,rfl⟩
  obtain ⟨hv,rv⟩ := jump (j := 34) hz'.self (loaded ha hz') .e 14 ev (i = a.events)
    flag2 (by decide) (by unfold length;decide)
  rw [hz'.memory] at hv
  have both (l : Log) (d : List DataAccess) (rest : Runs e m a v l d) :
      Runs e m a u ((e.base+addr 10,pre10)::(e.base+addr 13,pre13)::
        (e.base+addr 15,pre15)::(e.base+addr 18,pre18)::l) d :=
    front _ _ (prepend ha hy (loaded ha hy) (enc15 p).1 (enc15 p).2 ez rfl rfl rfl (items := []) rfl
      (prepend ha hz' (loaded ha hz') (enc18 p).1 (enc18 p).2 ev rfl rfl rfl (items := []) rfl rest))
  have same : v.regs = u.regs := by rw [rv,rz,ry,rx]
  cases n with
  | zero =>
    rw [scanPath,scanData,ite_eq_right hz]
    rw [ite_eq_left (show i = a.events by unfold steps at le;omega)] at hv
    apply both
    apply compact he ha hv
    · rw [same,h.base]
    · rw [same,h.size]
    · rw [same,h.pos,show i = steps a by omega];rfl
  | succ j =>
    have hi := beforeLast le
    rw [scanPath,scanData]
    rw [ite_eq_right (Nat.ne_of_lt hi.2)] at hv
    have H : Scanning e a i 20 v :=
      ⟨hv,by rw [same,h.base],by rw [same,h.size],by rw [same,h.pos],by rw [same,h.left]⟩
    obtain ⟨w,hw,go⟩ := advanceEvent he ha H hi.2 hi.1
    exact both _ _ (go _ _ (ih j rfl w hw))

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,pre0) :: (e.base+addr 3,pre3) :: (e.base+addr 7,pre7) :: scanPath e a 0 (steps a)

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.amount,8⟩ :: ⟨false,addr (lenPtr a),8⟩ :: scanData e a 0 (steps a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.preset


  have base : e.cpu.regs.get .rdi = addr a.list := ha.2.argValues 0 (by simp [argsList])
  have amt : e.cpu.regs.get .rsi = addr a.amount := ha.2.argValues 1 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s3,e0⟩ : ∃ s, s = step pre0 e.cpu := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.amount a.requested (by rw [amt];exact BitVec.add_zero _)
    he.amountFit (by rw [mem,he.amountEq])
  obtain ⟨s7,e3⟩ : ∃ s, s = step pre3 s3 := ⟨_,rfl⟩
  have ptr : s3.regs.get .rdi + addr 16 = addr (lenPtr a) := by
    rw [r3 _ (by decide),base,← BitVec.ofNat_add];rfl
  obtain ⟨H7,v7,r7⟩ := read3 H3 e3 (lenPtr a) a.size ptr (by unfold Fits;omega) (by rw [mem,he.sizeEq])
  have acc0 : accessOf pre0 e.cpu = [⟨false,addr a.amount,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre0,readAt,Ea.addr,Ea.offset,amt]
  have acc3 : accessOf pre3 s3 = [⟨false,addr (lenPtr a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre3,readAt,Ea.addr,Ea.offset,← ptr]
  obtain ⟨s10,e7⟩ : ∃ s, s = step pre7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,v10,r10⟩ := clearIndex H7 e7
  have h : Scanning e a 0 10 s10 := by
    refine ⟨H10,?_,?_,?_,?_⟩
    · rw [r10 _ (by decide),r7 _ (by decide),r3 _ (by decide),base]
    · rw [r10 _ (by decide),v7]
    · rw [v10,first he];rfl
    · rw [r10 _ (by decide),r7 _ (by decide),v3];rfl
  have rest := prepend ha H7 (loaded ha H7) (enc7 p).1 (enc7 p).2 e7 rfl rfl rfl (items := []) rfl
    (scanRun he ha (steps a) 0 h (Nat.zero_add _))
  have t := prepend ha H3 (by rw [H3.memory];exact code) (enc3 p).1 (enc3 p).2 e3 rfl rfl rfl acc3 rest
  exact prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 t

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
    intro x hx
    simp only [loopData,rowData,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact sourceReadable he hi
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact Or.inr (inRange (by omega) hi)
    · exact ih (n+1) (by omega) x hx


private theorem compactAllowed (e : Env) {m : Memory} {a : Args} (he : Entry m a) :
    ∀ x ∈ compactData e a, Allowed e a x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · have := bounds he
    exact .inr (show Access a true (addr (lenPtr a)) from fun _ hj =>
      Or.inl (cwWithin (show Fits (lenPtr a) 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj))
  · unfold extraData at hx
    split at hx
    · exact .inl (List.mem_singleton.mp hx)
    · exact loopAllowed e he 0 _ (Nat.zero_add _) x hx


private theorem scanAllowed (e : Env) {m : Memory} {a : Args} (he : Entry m a)
    (i n : Nat) (le : i+n = steps a) : ∀ x ∈ scanData e a i n, Allowed e a x := by
  induction n generalizing i with
  | zero => exact compactAllowed e he
  | succ j ih =>
    intro x hx
    rw [scanData] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inr (eventAccess he (beforeLast le).2)
    · exact ih _ (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have amt : Access a false (addr a.amount) :=
    fun _ hj => Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)
  have len : Access a false (addr (lenPtr a)) :=
    fun _ hj => Or.inr (cwWithin he.listFit (by omega : 16+8 ≤ 24+a.size) hj)
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact .inr amt
  · exact .inr len
  · exact scanAllowed e he 0 _ (Nat.zero_add _) x hx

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



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 2 + 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loopPath]
    simp only [rowPath,List.length_cons,ih]
    omega

private theorem compactSize (e : Env) (a : Args) :
    (compactPath e a).length ≤ 7 + 6 * count a := by
  unfold compactPath extraPath
  split <;> simp only [exitPath,pathSize,List.length_nil,List.length_cons] <;> omega


private theorem scanSize (e : Env) (a : Args) (i n : Nat) :
    (scanPath e a i n).length ≤ 11 + 6 * count a + 8*n := by
  induction n generalizing i with
  | zero =>
    have := compactSize e a
    rw [scanPath];split <;> simp only [List.length_cons] <;> omega
  | succ j ih =>
    have := ih (i+1)
    rw [scanPath];simp only [List.length_cons];omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · have := scanSize e a 0 (steps a)
    simp only [trace,List.length_cons,stepBound]
    omega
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
  have sp (i n : Nat) : scanPath e₁ a i n = scanPath e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanPath,compactPath,extraPath,same,hp.1,exitPath]
    | succ j ih =>
      rw [scanPath,scanPath,ih]
      simp only [hp.1]
  have sd (i n : Nat) : scanData e₁ a i n = scanData e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanData,compactData,extraData,returnData,data,hp.2.2.2.2.2.1]
    | succ j ih => rw [scanData,scanData,ih]
  simp only [trace,accesses,sp,sd,hp.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeOutConsume.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x40000, 0x30000, 0, 0, 0, fun _ => 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.list)).set .rsi (addr args.amount)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    case complete => exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    case boundaries => intro i hi;change i ≤ 0 at hi;rw [show i = 0 by omega];rfl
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

      · change ¬(Within 0x30000 8 p ∨ Within 0x40000 24 p)
        unfold Within
        omega
      · change ¬(Within 0x40010 8 p ∨ Within 0x40018 0 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x40010 8 p ∨ Within 0x40018 0 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 75 from rfl];bv_omega

end Lantern.X86_64.NodeOutConsume
