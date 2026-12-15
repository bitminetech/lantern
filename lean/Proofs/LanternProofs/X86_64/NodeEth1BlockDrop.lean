import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.NodeEth1BlockDrop.Program
namespace Lantern.X86_64.NodeEth1BlockDrop

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1BlockDrop Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def rowPath (e : Env) (l : Log) :=
  (e.base+addr 21,pre21) :: (e.base+addr 25,pre25) :: (e.base+addr 28,pre28) ::
  (e.base+addr 32,decrement) :: (e.base+addr 36,pre36) :: l

def rowData (a : Args) (n : Nat) (l : List DataAccess) :=
  ⟨false,addr (src a+n*8),8⟩ :: ⟨true,addr (dst a+n*8),8⟩ :: l

def loopPath (e : Env) : Nat → Log
  | 0 => exitPath e 38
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
    X86.step (pre28) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 8 s.flags)).setReg .q .rdi
        (s.regs.get .rdi + 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (pre28) s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + 8 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _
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


private structure Ready (e : Env) (m : Memory) (a : Args) (n left : Nat) (s : Cpu) : Prop where
  atPC : At e s 21 s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  srcPtr : s.regs.get .rdi = addr (dst a+n*8)
  counter : s.regs.get .rax = addr left
  done : Progress m a s.mem.read n

private theorem readEntry {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 21 mem) (hb : b = step (pre21) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (88) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 25 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (pre21) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rdi + addr (88)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre21,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step pre25 s = (s.writeMem .q (s.regs.get .rdi) (s.regs.get .rcx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre25,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl


private theorem moveWord {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {n left : Nat} (h : Ready e m a n left s) (hi : n < count a) :
    ∃ b, At e b 28 b.mem ∧ bytesLoaded (imageBytes a.preset) e.base b.mem ∧
      b.regs.get .rdi = addr (dst a+n*8) ∧ b.regs.get .rax = addr left ∧
      Progress m a b.mem.read (n+1) ∧ ∀ l acc, Runs e m a b l acc →
        Runs e m a s ((e.base+addr 21,pre21)::(e.base+addr 25,pre25)::l) (rowData a n acc) := by
  have bd := wordBounds he hi
  have ptr : s.regs.get .rdi + addr 88 = addr (src a+n*8) := by
    rw [h.srcPtr,← BitVec.ofNat_add]
    congr 1;unfold src dst;omega
  let val := u64At s.mem.read (src a+n*8)
  obtain ⟨x,ex⟩ : ∃ b, b = step pre21 s := ⟨_,rfl⟩
  obtain ⟨hx,vx,rx⟩ := readEntry h.atPC ex _ val ptr bd.2.1 rfl
  have loc : x.regs.get .rdi = addr (dst a+n*8) := by rw [rx _ (by decide),h.srcPtr]
  let buf := s.mem.writeSize .q (addr (dst a+n*8)) (addr val)
  obtain ⟨v,ev⟩ : ∃ b, b = step pre25 x := ⟨_,rfl⟩
  have hv : At e v 28 buf := by
    rw [ev,wordStep hx.live,loc,vx]
    refine ⟨hx.live,by rw [Cpu.setRip_rip,hx.pc,BitVec.add_assoc];rfl,?_,hx.regs,hx.direction,hx.fp⟩
    change x.mem.writeSize _ _ _ = _
    rw [hx.memory]
  have rv : v.regs = x.regs := by rw [ev,wordStep hx.live];rfl
  have rd : accessOf pre21 s = [⟨false,addr (src a+n*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre21,readAt,Ea.addr,Ea.offset,← ptr]
  have wr : accessOf pre25 x = [⟨true,addr (dst a+n*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre25,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha h.bytes (dst a+n*8) val bd.1 (SeenSize.u64At_lt _ _) (allow hi)
  refine ⟨v,hv.self,by rw [hv.memory];exact img,by rw [rv,loc],by rw [rv,rx _ (by decide),h.counter],?_,?_⟩
  · rw [hv.memory]
    exact advance he h.done hi w
  · intro l acc rest
    have a1 := prepend ha hx (by rw [hx.memory];exact h.bytes) (enc25 _).1 (enc25 _).2 ev rfl rfl rfl wr rest
    exact prepend ha h.atPC h.bytes (enc21 _).1 (enc21 _).2 ex rfl rfl rfl rd a1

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

  obtain ⟨c,hc,code0,source,cnt0,done,pre⟩ := moveWord he ha h0 hi
  apply pre
  let p := a.preset
  obtain ⟨b,eb⟩ : ∃ b, b = step pre28 c := ⟨_,rfl⟩
  obtain ⟨hb,vb,sb⟩ := upSrcWrite hc eb
  obtain ⟨f,ef⟩ : ∃ f, f = step decrement b := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hb ef
  have cnt : b.regs.get .rax = addr (left+1) := by rw [sb _ (by decide),cnt0]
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
  obtain ⟨g,eg⟩ : ∃ g, g = step pre36 f := ⟨_,rfl⟩
  have code (v : Cpu) (eq : v.mem = c.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ code0
  have H : At e f 36 f.mem := hf.self
  obtain ⟨hg,sg⟩ := jump (j := 21) H (code f hf.memory) .ne (-17) eg _ neq
    (by decide) (by unfold length;decide)
  have mem : g.mem = c.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e left) (loopData e a (n+1) left) by
    have a3 := prepend ha hf (code f hf.memory) (enc36 p).1 (enc36 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hb (code b hb.memory) (enc32 p).1 (enc32 p).2 ef rfl rfl rfl (items := []) rfl a3

    exact prepend ha hc code0 (enc28 p).1 (enc28 p).2 eb rfl rfl rfl (items := []) rfl a2
  have cp := done
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    apply finish he ha hg.self (code g mem) (enc38 p) (enc40 p)
    rw [mem]
    rw [show n+1 = count a by omega] at cp
    exact after he cp
  | succ j =>
    simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,ite_true] at hg
    apply ih j rfl

    refine ⟨hg.self,code g mem,?_,?_,by rw [mem];exact cp⟩

    · rw [sg,sf _ (by decide),vb,source,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add,
        show dst a+n*8+8 = dst a+(n+1)*8 by omega]
    · rw [sg,vf,cnt]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1
private theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
    (Value.imulPair .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)).1 = BitVec.ofNat 64 (k * c) := by
  have hklt : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclt : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmk : Value.msb .q (BitVec.ofNat 64 k) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hklt]
    exact Nat.testBit_lt_two_pow hk
  have hmc : Value.msb .q (BitVec.ofNat 64 c) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hclt]
    exact Nat.testBit_lt_two_pow hc
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits,
    Bool.false_eq_true, ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (pre0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (pre0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,pre0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem pre3Step {s : Cpu} (h : s.ms = none) :
    X86.step pre3 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


private theorem testSize {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step pre3 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .e b.flags = decide (s.regs.get .rax = 0#64) := by
  rw [hb,pre3Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

private theorem publishStep {s : Cpu} (h : s.ms = none) :
    step pre12 s = (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,pre12,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl


private theorem product {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 17 mem) (hb : b = step pre17 s) :
    At e b 21 mem ∧ b.regs.get .rax = (Value.imulPair .q (s.regs.get .rax) 11).1 ∧
      b.regs.get .rdi = s.regs.get .rdi := by
  have hh := step_imulr .q .rax (.reg .rax) (some 11)
    (s := s) (len := 4) (by simp [Live,h.live]) (by decide) rfl
  rw [hb,pre17,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand,getReg_q,Value.writeView_q]

def extraPath (e : Env) (a : Args) : Log :=
  if total a = 0 then exitPath e 38 else (e.base+addr 17,pre17) :: loopPath e (count a)

def extraData (e : Env) (a : Args) :=
  if total a = 0 then returnData e else loopData e a 0 (count a)

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,pre0) :: (e.base+addr 3,pre3) :: (e.base+addr 6,pre6) ::
  (if a.size = 0 then exitPath e 38 else
    (e.base+addr 8,decrement) :: (e.base+addr 12,pre12) :: (e.base+addr 15,pre15) :: extraPath e a)

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.amount,8⟩ :: (if a.size = 0 then returnData e else
    ⟨true,addr a.amount,8⟩ :: extraData e a)

private theorem dispatch {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {u : Cpu} (H : At e u 8 e.cpu.mem) (base : u.regs.get .rdi = addr a.list)
    (amt : u.regs.get .rsi = addr a.amount) (size : u.regs.get .rax = addr a.size)
    (nz : a.size ≠ 0) :
    Runs e m a u ((e.base+addr 8,decrement) :: (e.base+addr 12,pre12) :: (e.base+addr 15,pre15) :: extraPath e a)
      (⟨true,addr a.amount,8⟩ :: extraData e a) := by
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let p := a.preset
  have bd := bounds he
  obtain ⟨y,ey⟩ : ∃ s, s = step decrement u := ⟨_,rfl⟩
  obtain ⟨hy,vy,fl,ry⟩ := decCountWrite H ey
  have val : y.regs.get .rax = addr (total a) := by
    rw [vy,size];change addr a.size - addr 1 = _
    rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,show total a+1 = a.size by unfold total;omega]
  have loc : y.regs.get .rsi = addr a.amount := by rw [ry _ (by decide),amt]
  let buf := e.cpu.mem.writeSize .q (addr a.amount) (addr (total a))
  obtain ⟨v,ev⟩ : ∃ s, s = step pre12 y := ⟨_,rfl⟩
  have hv : At e v 15 buf := by
    rw [ev,publishStep hy.live,loc,val]
    refine ⟨hy.live,by rw [Cpu.setRip_rip,hy.pc,BitVec.add_assoc];rfl,?_,hy.regs,hy.direction,hy.fp⟩
    change y.mem.writeSize _ _ _ = _
    rw [hy.memory]
  have rv : v.regs = y.regs := by rw [ev,publishStep hy.live];rfl
  have acc : accessOf pre12 y = [⟨true,addr a.amount,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre12,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.amount (total a) he.amountFit (by omega) (fun _ hp => .inl hp)
  have flag : Cc.eval .e v.flags = decide (total a = 0) := by
    rw [show v.flags = y.flags by rw [ev,publishStep hy.live];rfl]
    have eq : addr a.size = 1#64 ↔ total a = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change a.size = 1 ↔ _
      unfold total;omega
    rw [size] at fl
    change (!y.flags.zf) = decide (addr a.size ≠ 1#64) at fl
    change y.flags.zf = _
    simpa only [ne_eq,eq,decide_not,Bool.not_not] using congrArg Bool.not fl
  obtain ⟨x,ex⟩ : ∃ s, s = step pre15 v := ⟨_,rfl⟩
  obtain ⟨hx,rx⟩ := jump (j := 38) (p := p) hv.self (by rw [hv.memory];exact img)
    .e 21 ex (total a = 0) flag (by decide) (by unfold length;decide)
  rw [hv.memory] at hx
  suffices run : Runs e m a x (extraPath e a) (extraData e a) by
    have j := prepend ha hv (by rw [hv.memory];exact img) (enc15 p).1 (enc15 p).2 ex rfl rfl rfl (items := []) rfl run
    have z := prepend ha hy (loaded ha hy) (enc12 p).1 (enc12 p).2 ev rfl rfl rfl acc j
    exact prepend ha H (loaded ha H) (enc8 p).1 (enc8 p).2 ey rfl rfl rfl (items := []) rfl z
  split at hx
  next hz =>
    simp only [extraPath,extraData,ite_eq_left hz]
    apply finish he ha hx.self (by rw [hx.memory];exact img) (enc38 p) (enc40 p)
    rw [hx.memory];apply after he;rw [show count a = 0 by unfold count;rw [hz],← mem];exact start w
  next ht =>
    simp only [extraPath,extraData,ite_eq_right ht]
    obtain ⟨z,ez⟩ : ∃ s, s = step pre17 x := ⟨_,rfl⟩
    obtain ⟨hz,vz,rz⟩ := product hx ez
    have ready : Ready e m a 0 (count a) z := by
      refine ⟨hz.self,by rw [hz.memory];exact img,?_,?_,?_⟩
      · rw [rz,rx,rv,ry _ (by decide),base];rfl
      · rw [vz,rx,rv,val]
        have : total a < 2^63 := by unfold count at bd;omega
        exact imulPair_q_of_small (total a) 11 this (by decide)
      · rw [hz.memory,← mem];exact start w
    have run : Runs e m a z (loopPath e (count a)) (loopData e a 0 (count a)) := by
      obtain ⟨j,eq⟩ : ∃ j, count a = j+1 := ⟨count a-1,by unfold count;omega⟩
      rw [eq] at ready ⊢
      exact loop he ha ready (by omega)
    exact prepend ha hx (by rw [hx.memory];exact img) (enc17 p).1 (enc17 p).2 ez rfl rfl rfl (items := []) rfl run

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
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.amount a.size (by rw [amt];exact BitVec.add_zero _)
    he.amountFit (by rw [mem,he.sizeEq])
  have acc0 : accessOf pre0 e.cpu = [⟨false,addr a.amount,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,pre0,readAt,Ea.addr,Ea.offset,amt]
  obtain ⟨s6,e3⟩ : ∃ s, s = step pre3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,r6,flag⟩ := testSize H3 e3
  have eq : addr a.size = 0#64 ↔ a.size = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  simp only [v3,eq] at flag
  obtain ⟨s8,e6⟩ : ∃ s, s = step pre6 s6 := ⟨_,rfl⟩
  obtain ⟨H8,r8⟩ := jump (j := 38) H6.self (loaded ha H6)
    .e 30 e6 (a.size = 0) flag (by decide) (by unfold length;decide)
  rw [H6.memory] at H8
  unfold trace accesses
  split
  next hz =>
    rw [ite_eq_left hz] at H8
    have rest := finish he ha H8.self (loaded ha H8) (enc38 p) (enc40 p)
      (by rw [H8.memory,mem];exact after he (empty he hz))
    have k := prepend ha H6 (loaded ha H6) (enc6 p).1 (enc6 p).2 e6 rfl rfl rfl (items := []) rfl rest
    have t := prepend ha H3 (loaded ha H3) (enc3 p).1 (enc3 p).2 e3 rfl rfl rfl (items := []) rfl k
    exact prepend ha H0 code (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 t
  next nz =>
    rw [ite_eq_right nz] at H8
    have rest := dispatch he ha H8 (by rw [r8,r6,r3 _ (by decide),base])
      (by rw [r8,r6,r3 _ (by decide),amt]) (by rw [r8,r6,v3]) nz
    have k := prepend ha H6 (loaded ha H6) (enc6 p).1 (enc6 p).2 e6 rfl rfl rfl (items := []) rfl rest
    have t := prepend ha H3 (loaded ha H3) (enc3 p).1 (enc3 p).2 e3 rfl rfl rfl (items := []) rfl k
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
    · exact .inr (accessRead he hi)
    · exact .inr (accessWrite he hi)
    · exact ih (n+1) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact .inr (show Access a false (addr a.amount) from fun _ hj =>
      Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj))
  · split at hx
    · exact .inl (List.mem_singleton.mp hx)
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact .inr (show Access a true (addr a.amount) from fun _ hj =>
          Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj))
      · unfold extraData at hx
        split at hx
        · exact .inl (List.mem_singleton.mp hx)
        · exact loopAllowed e he 0 _ (Nat.zero_add _) x hx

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



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 2 + 5*n := by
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
    split <;> simp only [exitPath,pathSize,List.length_nil,List.length_cons] <;> first | omega | (split <;> simp only [exitPath,pathSize,List.length_nil,List.length_cons] <;> omega)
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeEth1BlockDrop.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x40000, 0x30000, 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.list)).set .rsi (addr args.amount)).set .rsp 0x10008 }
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
        rw [bodySize,show length .minimal = 41 from rfl]; bv_omega

      · change ¬(Within 0x30000 8 p ∨ Within 0x40000 0 p)
        unfold Within
        omega
      · change ¬(Within 0x30000 8 p ∨ Within 0x40000 0 p)
        unfold Within
        omega
    · intro p hp
      change Within 0x30000 8 p ∨ Within 0x40000 0 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 41 from rfl];bv_omega

end Lantern.X86_64.NodeEth1BlockDrop
