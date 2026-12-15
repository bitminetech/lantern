import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.AppDvPut.Program
namespace Lantern.X86_64.AppDvPut

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDvPut Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def rowPath (e : Env) (l : Log) :=
  (e.base+addr 42,op42) ::
  (e.base+addr 45,op45) ::
  (e.base+addr 48,op48) ::
  (e.base+addr 52,op52) ::
  (e.base+addr 56,decrement) ::
  (e.base+addr 60,back) ::
  l

def rowData (a : Args) (n : Nat) (l : List DataAccess) :=
  ⟨false,addr (src a+n),1⟩ :: ⟨true,addr (dst a+n),1⟩ :: l

def loopPath (e : Env) : Nat → Log
  | 0 => exitPath e 62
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
    X86.step (op48) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi
        (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op48) s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + 1 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upDstStep {s : Cpu} (h : s.ms = none) :
    X86.step (op52) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdx) 1 s.flags)).setReg .q .rdx
        (s.regs.get .rdx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op52) s) :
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


private theorem op42Step {s : Cpu} (h : s.ms = none) :
    X86.step op42 s =
      (s.setReg .q .rcx ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rcx { base := some .rdi } 3 rfl
  rw [op42,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]


private theorem op45Step {s : Cpu} (h : s.ms = none) :
    X86.step op45 s = (s.writeMem .b (s.regs.get .rdx + 8#64)
      (s.getReg .b .rcx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem] <;> rfl

private structure Ready (e : Env) (m : Memory) (a : Args) (n left : Nat) (s : Cpu) : Prop where
  atPC : At e s 42 s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  srcPtr : s.regs.get .rdi = addr (src a+n)
  ptr : s.regs.get .rdx = addr (a.line+a.used+n)
  counter : s.regs.get .rax = addr left
  done : Progress m a s.mem.read n

private theorem copyByte {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n left : Nat} (h : Ready e m a n left s) (hi : n < count a) :
    ∃ b, At e b 48 b.mem ∧ bytesLoaded (imageBytes a.preset) e.base b.mem ∧
      b.regs.get .rdi = addr (src a+n) ∧ b.regs.get .rdx = addr (a.line+a.used+n) ∧
      b.regs.get .rax = addr left ∧ Progress m a b.mem.read (n+1) ∧
      ∀ l acc, Runs e m a b l acc →
        Runs e m a s ((e.base+addr 42,op42)::(e.base+addr 45,op45)::l) (rowData a n acc) := by
  have H := h.atPC
  obtain ⟨v,hv⟩ : ∃ v, v = step op42 s := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step op45 v := ⟨_,rfl⟩
  have V : At e v 45 s.mem := by
    rw [hv,op42Step H.live]
    refine h.atPC.same (len := 3) H.live rfl rfl ?_ rfl rfl
    intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have B : At e b 48 b.mem := by
    rw [hb,op45Step V.live]
    exact ⟨V.live,by rw [Cpu.setRip_rip,V.pc,BitVec.add_assoc];rfl,rfl,V.regs,V.direction,V.fp⟩
  have ptr : v.regs.get .rdx + 8#64 = addr (dst a+n) := by
    have eq : v.regs.get .rdx = s.regs.get .rdx := by rw [hv,op42Step H.live];rfl
    rw [eq,h.ptr,show 8#64 = addr 8 from rfl,← BitVec.ofNat_add,
      show a.line+a.used+n+8 = dst a+n by unfold dst;omega]
  have value : v.regs.get .rcx = (s.mem.read (addr (src a+n))).setWidth 64 := by
    rw [hv,op42Step H.live,h.srcPtr];rfl
  have bm : b.mem = s.mem.writeSize .b (addr (dst a+n)) ((s.mem.read (addr (src a+n))).setWidth 64) := by
    rw [hb,op45Step V.live,ptr]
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
  · rw [hb,op45Step V.live,hv,op42Step H.live];exact h.srcPtr
  · rw [hb,op45Step V.live,hv,op42Step H.live];exact h.ptr
  · rw [hb,op45Step V.live,hv,op42Step H.live];exact h.counter
  intro l acc rest
  have rd : accessOf op42 s = [⟨false,addr (src a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op42,Ea.addr,Ea.offset,h.srcPtr]
  have wr : accessOf op45 v = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op45,Ea.addr,Ea.offset,ptr]
  have code : bytesLoaded (imageBytes a.preset) e.base v.mem := V.memory.symm ▸ h.bytes
  have t := prepend ha V code (enc45 _).1 (enc45 _).2 hb rfl rfl rfl wr rest
  exact prepend ha H h.bytes (enc42 _).1 (enc42 _).2 hv rfl rfl rfl rd t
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
  obtain ⟨b,eb⟩ : ∃ b, b = step op48 c := ⟨_,rfl⟩
  obtain ⟨hb,vb,sb⟩ := upSrcWrite hc eb
  obtain ⟨d,ed⟩ : ∃ d, d = step op52 b := ⟨_,rfl⟩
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
  have H : At e f 60 f.mem := hf.self
  obtain ⟨hg,sg⟩ := jump (j := 42) H (code f hf.memory) .ne (-20) eg _ neq
    (by decide) (by unfold length;decide)
  have mem : g.mem = c.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e left) (loopData e a (n+1) left) by
    have a3 := prepend ha hf (code f hf.memory) (enc60 p).1 (enc60 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (enc56 p).1 (enc56 p).2 ef rfl rfl rfl (items := []) rfl a3

    have a1 := prepend ha hb (code b hb.memory) (enc52 p).1 (enc52 p).2 ed rfl rfl rfl (items := []) rfl a2
    exact prepend ha hc code0 (enc48 p).1 (enc48 p).2 eb rfl rfl rfl (items := []) rfl a1
  have cp := done
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    apply finish he ha hg.self (code g mem) (enc62 p) (enc64 p)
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
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read4 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 4 mem) (hb : b = step (op4) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 7 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op4) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op4,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read7 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 7 mem) (hb : b = step (op7) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 11 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op7) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rsi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op7,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read24 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 24 mem) (hb : b = step (op24) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 27 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op24) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op24,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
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

private theorem step11 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op11 s) :
    At e b (k+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op11 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .r8) s.flags)).setReg .q .rcx (s.regs.get .rcx - s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step27 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op27 s) :
    At e b (k+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rcx) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op27 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rcx) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rcx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step33 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op33 s) :
    At e b (k+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx + s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op33 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (s.regs.get .r8) s.flags)).setReg .q .rcx (s.regs.get .rcx + s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step39 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op39 s) :
    At e b (k+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + s.regs.get .r8) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op39 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (s.regs.get .r8) s.flags)).setReg .q .rdx (s.regs.get .rdx + s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step30 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op30 s) :
    At e b (k+3) mem ∧ b.regs.get .rcx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op30 s = (s.setReg .q .rcx (s.regs.get .rax)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem op19Step {s : Cpu} (h : s.ms = none) :
    X86.step op19 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


private theorem step19 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op19 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .e b.flags = decide (s.regs.get .rax = 0#64) := by
  rw [hb,op19Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

private theorem failStep {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step shortage s) :
    At e b (k+5) mem ∧ b.regs.get .rax = 1 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step shortage s = (s.setReg .d .rax 1).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,shortage,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def extraPath (e : Env) (a : Args) : Log :=
  if count a = 0 then exitPath e 62 else
  (e.base+addr 24,op24) ::
  (e.base+addr 27,op27) ::
  (e.base+addr 30,op30) ::
  (e.base+addr 33,op33) ::
  (e.base+addr 36,op36) ::
  (e.base+addr 39,op39) ::
  loopPath e (count a)

def extraData (e : Env) (a : Args) : List DataAccess :=
  if count a = 0 then returnData e else
  ⟨false,addr a.slice,8⟩ :: ⟨true,addr a.line,8⟩ :: loopData e a 0 (count a)

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+addr 0,op0) ::
  (e.base+addr 4,op4) ::
  (e.base+addr 7,op7) ::
  (e.base+addr 11,op11) ::
  (e.base+addr 14,compare) :: (e.base+addr 17,op17) ::
  if a.cap-a.used < a.size then [(e.base+addr 65,shortage),(e.base+addr 70,returnInstr)] else
  (e.base+addr 19,op19) :: (e.base+addr 22,op22) :: extraPath e a

def accesses (e : Env) (_m : Memory) (a : Args) :=
  ⟨false,addr (a.slice+8),8⟩ :: ⟨false,addr a.line,8⟩ :: ⟨false,addr (a.slice+16),8⟩ ::
  if a.cap-a.used < a.size then returnData e else extraData e a

private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step op36 s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rcx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op36,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem copyStart {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s24 : Cpu} (H24 : At e s24 24 e.cpu.mem) (good : Enough a) (nz : count a ≠ 0)
    (ptr : s24.regs.get .rdi = addr a.bytes) (desc : s24.regs.get .rsi = addr a.slice)
    (line : s24.regs.get .rdx = addr a.line) (cap : s24.regs.get .rax = addr (count a))
    (len : s24.regs.get .r8 = addr a.used) :
    Runs e m a s24 (extraPath e a) (extraData e a) := by
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let p := a.preset
  have bd := bounds he
  simp only [extraPath,extraData,ite_eq_right nz]
  obtain ⟨s27,e24⟩ : ∃ s, s = step op24 s24 := ⟨_,rfl⟩
  obtain ⟨H27,v27,r27⟩ := read24 H24 e24 a.slice a.offset (by rw [desc];exact BitVec.add_zero _)
    (by unfold Fits;omega) (by rw [mem,he.offsetEq])
  have acc24 : accessOf op24 s24 = [⟨false,addr a.slice,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op24,readAt,Ea.addr,Ea.offset,desc]
  obtain ⟨s30,e27⟩ : ∃ s, s = step op27 s27 := ⟨_,rfl⟩
  obtain ⟨H30,v30,r30⟩ := step27 H27 e27
  obtain ⟨s33,e30⟩ : ∃ s, s = step op30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,v33,r33⟩ := step30 H30 e30
  obtain ⟨s36,e33⟩ : ∃ s, s = step op33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,v36,r36⟩ := step33 H33 e33

  have loc : s36.regs.get .rdx = addr a.line := by
    rw [r36 _ (by decide),r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),line]
  have val : s36.regs.get .rcx = addr (total a) := by
    rw [v36,v33,r33 _ (by decide),r30 _ (by decide),r30 _ (by decide),r27 _ (by decide),
      r27 _ (by decide),len,cap,BitVec.add_comm,← BitVec.ofNat_add];rfl
  obtain ⟨s39,e36⟩ : ∃ s, s = step op36 s36 := ⟨_,rfl⟩
  let buf := e.cpu.mem.writeSize .q (addr a.line) (addr (total a))
  have H39 : At e s39 39 buf := by
    rw [e36,wordStep H36.live,loc,val]
    refine ⟨H36.live,by rw [Cpu.setRip_rip,H36.pc,BitVec.add_assoc];rfl,?_,H36.regs,H36.direction,H36.fp⟩
    change s36.mem.writeSize _ _ _ = _
    rw [H36.memory]
  have r39 : s39.regs = s36.regs := by rw [e36,wordStep H36.live];rfl
  have acc36 : accessOf op36 s36 = [⟨true,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op36,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.line (total a) (by unfold Fits;omega)
    (by omega) (fun _ hp => .inl hp)
  obtain ⟨s42,e39⟩ : ∃ s, s = step op39 s39 := ⟨_,rfl⟩
  obtain ⟨H42,v42,r42⟩ := step39 H39 e39

  have ready : Ready e m a 0 (count a) s42 := by
    refine ⟨H42.self,by rw [H42.memory];exact img,?_,?_,?_,?_⟩
    · rw [r42 _ (by decide),r39,r36 _ (by decide),r33 _ (by decide),v30,v27,r27 _ (by decide),ptr,
        ← BitVec.ofNat_add];rfl
    · rw [v42,r39,loc,r36 _ (by decide),r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),len,
        ← BitVec.ofNat_add];rfl
    · rw [r42 _ (by decide),r39,r36 _ (by decide),r33 _ (by decide),r30 _ (by decide),
        r27 _ (by decide),cap]
    · rw [H42.memory,← mem];exact start good w
  have a42 : Runs e m a s42 (loopPath e (count a)) (loopData e a 0 (count a)) := by
    obtain ⟨j,eq⟩ : ∃ j, count a = j+1 := ⟨count a-1,by omega⟩
    rw [eq] at ready ⊢
    exact loop he ha ready (by omega)
  have a39 := prepend ha H39 (by rw [H39.memory];exact img) (enc39 p).1 (enc39 p).2 e39 rfl rfl rfl (items := []) rfl a42
  have a36 := prepend ha H36 (by rw [H36.memory];exact code) (enc36 p).1 (enc36 p).2 e36 rfl rfl rfl acc36 a39
  have a33 := prepend ha H33 (by rw [H33.memory];exact code) (enc33 p).1 (enc33 p).2 e33 rfl rfl rfl (items := []) rfl a36
  have a30 := prepend ha H30 (by rw [H30.memory];exact code) (enc30 p).1 (enc30 p).2 e30 rfl rfl rfl (items := []) rfl a33
  have a27 := prepend ha H27 (by rw [H27.memory];exact code) (enc27 p).1 (enc27 p).2 e27 rfl rfl rfl (items := []) rfl a30
  have a24 := prepend ha H24 (by rw [H24.memory];exact code) (enc24 p).1 (enc24 p).2 e24 rfl rfl rfl acc24 a27
  exact a24

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.preset

  have bytes : e.cpu.regs.get .rdi = addr a.bytes := ha.2.argValues 0 (by simp [argsList])
  have desc : e.cpu.regs.get .rsi = addr a.slice := ha.2.argValues 1 (by simp [argsList])
  have line : e.cpu.regs.get .rdx = addr a.line := ha.2.argValues 2 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s4,e0⟩ : ∃ s, s = step op0 e.cpu := ⟨_,rfl⟩
  have ptr0 : e.cpu.regs.get .rsi + addr 8 = addr (a.slice+8) := by rw [desc,← BitVec.ofNat_add]
  obtain ⟨H4,v4,r4⟩ := read0 H0 e0 (a.slice+8) a.size ptr0 (by unfold Fits;omega) (by rw [mem,he.sizeEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr (a.slice+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,ptr0]
  obtain ⟨s7,e4⟩ : ∃ s, s = step op4 s4 := ⟨_,rfl⟩
  have ptr4 : s4.regs.get .rdx = addr a.line := by rw [r4 _ (by decide),line]
  obtain ⟨H7,v7,r7⟩ := read4 H4 e4 a.line a.used (by rw [ptr4];exact BitVec.add_zero _)
    (by unfold Fits;omega) (by rw [mem,he.usedEq])
  have acc4 : accessOf op4 s4 = [⟨false,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op4,readAt,Ea.addr,Ea.offset,ptr4]
  obtain ⟨s11,e7⟩ : ∃ s, s = step op7 s7 := ⟨_,rfl⟩
  have ptr7 : s7.regs.get .rsi + addr 16 = addr (a.slice+16) := by
    rw [r7 _ (by decide),r4 _ (by decide),desc,← BitVec.ofNat_add]
  obtain ⟨H11,v11,r11⟩ := read7 H7 e7 (a.slice+16) a.cap ptr7 (by unfold Fits;omega) (by rw [mem,he.capEq])
  have acc7 : accessOf op7 s7 = [⟨false,addr (a.slice+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op7,readAt,Ea.addr,Ea.offset,ptr7]
  obtain ⟨s14,e11⟩ : ∃ s, s = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,v14,r14⟩ := step11 H11 e11

  have room : s14.regs.get .rcx = addr (a.cap-a.used) := by
    rw [v14,v11,r11 _ (by decide),v7]
    change addr a.cap - addr a.used = _
    rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel he.room]
  have size : s14.regs.get .rax = addr a.size := by
    rw [r14 _ (by decide),r11 _ (by decide),r7 _ (by decide),v4]
  obtain ⟨s17,e14⟩ : ∃ s, s = step compare s14 := ⟨_,rfl⟩
  obtain ⟨H17,r17,cond,_⟩ := compareWrite H14 e14 (by omega : a.size < 2^64)
    (by omega : a.cap-a.used < 2^64) size room
  obtain ⟨s19,e17⟩ : ∃ s, s = step op17 s17 := ⟨_,rfl⟩
  obtain ⟨H19,r19⟩ := jump (j := 65) H17.self (by rw [H17.memory];exact code)
    .a 46 e17 (a.cap-a.used < a.size) cond (by decide) (by unfold length;decide)
  rw [H17.memory] at H19
  suffices branch : Runs e m a s19
      (if a.cap-a.used < a.size then [(e.base+addr 65,shortage),(e.base+addr 70,returnInstr)] else
        (e.base+addr 19,op19) :: (e.base+addr 22,op22) :: extraPath e a)
      (if a.cap-a.used < a.size then returnData e else extraData e a) by
    have a17 := prepend ha H17 (by rw [H17.memory];exact code) (enc17 p).1 (enc17 p).2 e17 rfl rfl rfl (items := []) rfl branch
    have a14 := prepend ha H14 (by rw [H14.memory];exact code) (enc14 p).1 (enc14 p).2 e14 rfl rfl rfl (items := []) rfl a17
    have a11 := prepend ha H11 (by rw [H11.memory];exact code) (enc11 p).1 (enc11 p).2 e11 rfl rfl rfl (items := []) rfl a14
    have a7 := prepend ha H7 (by rw [H7.memory];exact code) (enc7 p).1 (enc7 p).2 e7 rfl rfl rfl acc7 a11
    have a4 := prepend ha H4 (by rw [H4.memory];exact code) (enc4 p).1 (enc4 p).2 e4 rfl rfl rfl acc4 a7
    have a0 := prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a4

    exact a0
  split at H19
  next no =>
    simp only [ite_eq_left no]
    obtain ⟨s70,e65⟩ : ∃ s, s = step shortage s19 := ⟨_,rfl⟩
    obtain ⟨H70,v70,_⟩ := failStep H19 e65
    have post : Post m a (s70.regs.get .rax).toNat e.cpu.mem.read := by
      rw [v70,mem];exact rejected he no
    have tail := done he ha _ (enc70 p).1 (enc70 p).2 s70 H70 code post
    exact prepend ha H19 (by rw [H19.memory];exact code) (enc65 p).1 (enc65 p).2 e65 rfl rfl rfl (items := []) rfl tail
  next yes =>
    simp only [ite_eq_right yes]
    have good : Enough a := Nat.le_of_not_lt yes
    have val : s19.regs.get .rax = addr (count a) := by
      rw [r19,r17,size,show count a = a.size from Nat.min_eq_left good]
    obtain ⟨s22,e19⟩ : ∃ s, s = step op19 s19 := ⟨_,rfl⟩
    obtain ⟨H22,r22,flag⟩ := step19 H19 e19
    have eq : addr (count a) = 0#64 ↔ count a = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : count a < 2^64)]
      rfl
    simp only [val,eq] at flag
    obtain ⟨s24,e22⟩ : ∃ s, s = step op22 s22 := ⟨_,rfl⟩
    obtain ⟨H24,r24⟩ := jump (j := 62) H22.self (by rw [H22.memory];exact code)
      .e 38 e22 (count a = 0) flag (by decide) (by unfold length;decide)
    rw [H22.memory] at H24
    suffices a24 : Runs e m a s24 (extraPath e a) (extraData e a) by
      have a22 := prepend ha H22 (by rw [H22.memory];exact code) (enc22 p).1 (enc22 p).2 e22 rfl rfl rfl (items := []) rfl a24
      have a19 := prepend ha H19 (by rw [H19.memory];exact code) (enc19 p).1 (enc19 p).2 e19 rfl rfl rfl (items := []) rfl a22
      exact a19
    split at H24
    next stop =>
      simp only [extraPath,extraData,ite_eq_left stop]
      apply finish he ha H24.self (by rw [H24.memory];exact code) (enc62 p) (enc64 p)
      rw [H24.memory,mem]
      apply after he;rw [stop];exact empty he good stop
    next nz =>
      apply copyStart he ha H24 good nz
      · rw [r24,r22,r19,r17,r14 _ (by decide),r11 _ (by decide),r7 _ (by decide),r4 _ (by decide),bytes]
      · rw [r24,r22,r19,r17,r14 _ (by decide),r11 _ (by decide),r7 _ (by decide),r4 _ (by decide),desc]
      · rw [r24,r22,r19,r17,r14 _ (by decide),r11 _ (by decide),r7 _ (by decide),r4 _ (by decide),line]
      · rw [r24,r22,val]
      · rw [r24,r22,r19,r17,r14 _ (by decide),r11 _ (by decide),v7]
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
      exact Or.inr (.inr (inRange b.2.2.1 (by omega : n < a.size)))
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact Or.inr (inRange (by omega) hi)
    · exact ih (n+1) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have read (i : Nat) (h : i+8 ≤ 24) : Access a false (addr (a.slice+i)) :=
    fun _ hj => Or.inl (cwWithin he.sliceFit h hj)
  have store : Access a true (addr a.line) :=
    fun _ hj => Or.inl (cwWithin (show Fits a.line 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj)
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact .inr (read 8 (by decide))
  · exact .inr (fun _ hj => Or.inr (.inl (cwWithin he.lineFit (by omega : 0+8 ≤ 8+a.cap) hj)))
  · exact .inr (read 16 (by decide))
  · split at hx
    · exact .inl (List.mem_singleton.mp hx)
    · unfold extraData at hx
      split at hx
      · exact .inl (List.mem_singleton.mp hx)
      · simp only [List.mem_cons] at hx
        rcases hx with rfl|rfl|hx
        · exact .inr (read 0 (by decide))
        · exact .inr store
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



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 2 + 6*n := by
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
    split
    · simp only [List.length_nil,List.length_cons];omega
    · split <;> simp only [exitPath,pathSize,List.length_nil,List.length_cons] <;> omega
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
    fun q hq _ _ => hs.2 q hq, fun bad p _ => rollback hs.1 bad p, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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

abbrev ControlTrace : Prop := Lantern.Reference.AppDvPut.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x30000, 0x40000, 0, 0, 0, 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.bytes)).set .rsi (addr args.slice)).set .rdx (addr args.line)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 71 from rfl]; bv_omega

      · change ¬(Within 0x30000 24 p ∨ Within 0x40000 8 p ∨ Within 0x20038 0 p)
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p ∨ Within 0x40008 0 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p ∨ Within 0x40008 0 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 71 from rfl];bv_omega

end Lantern.X86_64.AppDvPut
