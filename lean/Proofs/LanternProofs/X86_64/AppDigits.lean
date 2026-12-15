import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.AppDigits.Program
namespace Lantern.X86_64.AppDigits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDigits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]



def loopPath (e : Env) (a : Args) : Nat → Log
  | 0 => exitPath e 34
  | n+1 => (e.base+addr 14,op14) :: (e.base+addr 16,op16) :: (e.base+addr 19,op19) ::
      (e.base+addr 23,op23) :: (e.base+addr 28,op28) :: (e.base+addr 32,op32) :: loopPath e a n

def loopData (e : Env) (a : Args) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨true,addr (dst a+n),1⟩ :: loopData e a n

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+addr 0,op0) :: (e.base+addr 3,op3) :: (e.base+addr 6,op6) ::
    (e.base+addr 9,op9) :: loopPath e a (count a)

def accesses (e : Env) (_m : Memory) (a : Args) :=
  (⟨false,addr a.value,8⟩ : DataAccess) :: ⟨false,addr a.len,8⟩ :: loopData e a (count a)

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


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (op28) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9
        (s.regs.get .r9 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op28) s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 - (1) ∧ Cc.eval .ne b.flags = decide (s.regs.get .r9 ≠ 1) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,decCountStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg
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


private theorem read0 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b (k+3) mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read3 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 3 mem) (hb : b = step (op3) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 6 mem ∧ b.regs.get .r9 = addr v ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step (op3) s = (s.setReg .q .r9 (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op3,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem stepDiv (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let d := s.regs.get .rcx
    let s' := X86.step op16 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; apply hrcx; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .rcx) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step op16 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rax .rdx (by decide)]
  · rfl
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem divWrite {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op16 s) {v : Nat} (hv : v < 2^64)
    (num : s.regs.get .rax = addr v) (zero : s.regs.get .rdx = 0) (ten : s.regs.get .rcx = 10) :
    At e b (k+3) mem ∧ b.regs.get .rax = addr (v/10) ∧ b.regs.get .rdx = addr (v%10) ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,mem',pc,df,fp,q,r,keep⟩ := stepDiv s h.live zero (by rw [ten];decide)
  refine ⟨h.same (len := 3) live pc mem' (fun g ha _ _ _ _ hd _ => keep g ha hd) df fp,?_,?_,keep⟩
  · rw [q,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl
  · rw [r,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl

private theorem step9 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op9 s) :
    At e b (k+5) mem ∧ b.regs.get .rcx = 10 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op9 s = (s.setReg .d .rcx (10)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step6 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op6 s) :
    At e b (k+3) mem ∧ b.regs.get .r8 = s.regs.get .rdx ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step op6 s = (s.setReg .q .r8 (s.regs.get .rdx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step19 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op19 s) :
    At e b (k+4) mem ∧ b.regs.get .rdx = s.regs.get .rdx + 48 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op19 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (48) s.flags)).setReg .q .rdx (s.regs.get .rdx + 48)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step14 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op14 s) :
    At e b (k+2) mem ∧ b.regs.get .rdx = 0 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op14 s = ({ s.setReg .d .rdx 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+2) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem op23Step {s : Cpu} (h : s.ms = none) :
    X86.step op23 s = (s.writeMem .b (s.regs.get .r8 + s.regs.get .r9 + (-1#64))
      (s.getReg .b .rdx)).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem,show Scale.s1.toVal = 1 from rfl] <;> rfl


variable {e : Env} {m : Memory} {a : Args}

private structure Row (e : Env) (m : Memory) (a : Args) (n v : Nat) (s : Cpu) : Prop where
  live : At e s 14 s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  num : s.regs.get .rax = addr v
  ten : s.regs.get .rcx = 10
  ptr : s.regs.get .r8 = addr (dst a)
  left : s.regs.get .r9 = addr n
  done : Progress m a s.mem.read n

private theorem digitCase (he : Entry m a) (ha : admitted e m a)
    {s14 : Cpu} {n v : Nat} (pref : Prefix a (n+1) v) (h : Row e m a (n+1) v s14) :
    ∃ t, At e t 28 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧
      t.regs.get .rax = addr (v/10) ∧ t.regs.get .rcx = 10 ∧
      t.regs.get .r8 = addr (dst a) ∧ t.regs.get .r9 = addr (n+1) ∧
      Progress m a t.mem.read n ∧
      ∀ l acc, Runs e m a t l acc → Runs e m a s14
        ((e.base+addr 14,op14) :: (e.base+addr 16,op16) :: (e.base+addr 19,op19) :: (e.base+addr 23,op23) :: l)
        (⟨true,addr (dst a+n),1⟩ :: acc) := by
  have H14 := h.live
  have code := h.code
  have := bounds he
  have le := pref.le
  obtain ⟨s16,e14⟩ : ∃ t, t = step op14 s14 := ⟨_,rfl⟩
  obtain ⟨H16,v16,r16⟩ := step14 H14 e14
  obtain ⟨s19,e16⟩ : ∃ t, t = step op16 s16 := ⟨_,rfl⟩
  obtain ⟨H19,v19,d19,r19⟩ := divWrite H16 e16 pref.bound (by rw [r16 _ (by decide),h.num]) v16 (by rw [r16 _ (by decide),h.ten])
  have num : s19.regs.get .rax = addr (v/10) := by rw [v19]
  have ten : s19.regs.get .rcx = 10 := by rw [r19 _ (by decide) (by decide),r16 _ (by decide),h.ten]
  have ptr : s19.regs.get .r8 = addr (dst a) := by rw [r19 _ (by decide) (by decide),r16 _ (by decide),h.ptr]
  have cnt : s19.regs.get .r9 = addr (n+1) := by rw [r19 _ (by decide) (by decide),r16 _ (by decide),h.left]
  have hi : n < count a := by omega
  obtain ⟨s23,e19⟩ : ∃ t, t = step op19 s19 := ⟨_,rfl⟩
  obtain ⟨H23,v23,r23⟩ := step19 H19 e19
  obtain ⟨s28,e23⟩ : ∃ t, t = step op23 s23 := ⟨_,rfl⟩
  have B : At e s28 28 s28.mem := by
    rw [e23,op23Step H23.live]
    exact ⟨H23.live,by rw [Cpu.setRip_rip,H23.pc,BitVec.add_assoc];rfl,rfl,H23.regs,H23.direction,H23.fp⟩
  have loc : s23.regs.get .r8 + s23.regs.get .r9 + (-1#64) = addr (dst a+n) := by
    rw [r23 _ (by decide),r23 _ (by decide),ptr,cnt]
    unfold addr
    rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc]
    bv_omega
  have value : s23.regs.get .rdx = addr (v%10+48) := by
    rw [v23,d19];unfold addr;rw [BitVec.ofNat_add];rfl
  have bm : s28.mem = s14.mem.writeSize .b (addr (dst a+n)) (addr (v%10+48) &&& Size.b.mask) := by
    rw [e23,op23Step H23.live,loc]
    simp [Cpu.setRip,Cpu.writeMem,Cpu.getReg,Value.trunc,value,H23.memory]
  have mask : (addr (v%10+48) &&& Size.b.mask).setWidth 8 = digit a.num (count a) n := by
    rw [← pref.last]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_and,
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have outside : ∀ q, q ≠ addr (dst a+n) → s28.mem.read q = s14.mem.read q := by
    intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
    intro i hi;rw [show i = 0 by omega];simpa using ne
  have done : Progress m a s28.mem.read n := by
    apply advance he h.done hi _ outside
    rw [bm]
    simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,mask]
  have hw : Writable a (addr (dst a+n)) := inRange (n := count a) (bounds he).1 hi
  have img : bytesLoaded (imageBytes a.preset) e.base s28.mem := by
    refine ⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    rw [outside (e.base + addr j.val) (fun eq => ha.2.dataApart (e.base + addr j.val) (by rw [eq];exact hw) inCode)]
    exact (code.2 j).2
  refine ⟨s28,B,img,?_,?_,?_,?_,done,?_⟩
  · rw [e23,op23Step H23.live];exact (r23 .rax (by decide)).trans num
  · rw [e23,op23Step H23.live];exact (r23 .rcx (by decide)).trans ten
  · rw [e23,op23Step H23.live];exact (r23 .r8 (by decide)).trans ptr
  · rw [e23,op23Step H23.live];exact (r23 .r9 (by decide)).trans cnt
  intro l acc r
  have wr : accessOf op23 s23 = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op23,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    exact loc
  have z23 := prepend ha H23 (by rw [H23.memory];exact code) (enc23 _).1 (enc23 _).2 e23 rfl rfl rfl wr r
  have z19 := prepend ha H19 (by rw [H19.memory];exact code) (enc19 _).1 (enc19 _).2 e19 rfl rfl rfl (items := []) rfl z23
  have z16 := prepend ha H16 (by rw [H16.memory];exact code) (enc16 _).1 (enc16 _).2 e16 rfl rfl rfl (items := []) rfl z19
  exact prepend ha H14 code (enc14 _).1 (enc14 _).2 e14 rfl rfl rfl (items := []) rfl z16

private theorem loop (he : Entry m a) (ha : admitted e m a) {s14 : Cpu} {n v : Nat}
    (pref : Prefix a n v) (h : Row e m a n v s14) (pos : 0 < n) : Runs e m a s14 (loopPath e a n) (loopData e a n) := by
  induction n generalizing v s14 with
  | zero => omega
  | succ n ih =>
    obtain ⟨s28,H28,code,num,ten,ptr,cnt,done,pre⟩ := digitCase he ha pref h
    obtain ⟨s32,e28⟩ : ∃ t, t = step op28 s28 := ⟨_,rfl⟩
    obtain ⟨H32,v32,flag,r32⟩ := decCountWrite H28 e28
    obtain ⟨s34,e32⟩ : ∃ t, t = step op32 s32 := ⟨_,rfl⟩
    have le := pref.le
    have := bounds he
    have neq : Cc.eval .ne s32.flags = decide (n ≠ 0) := by
      rw [flag,cnt]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h hz;apply h;rw [hz];rfl
      · intro h eq
        have hc := congrArg BitVec.toNat eq
        change (n+1) % 2^64 = 1 at hc
        omega
    obtain ⟨H34,r34⟩ := jump (j := 14) H32.self (by rw [H32.memory];exact code) .ne (-20) e32 _ neq
      (by decide) (by unfold length;decide)
    rw [H32.memory] at H34
    suffices run : Runs e m a s34 (loopPath e a n) (loopData e a n) by
      apply pre
      have z32 := prepend ha H32 (by rw [H32.memory];exact code) (enc32 _).1 (enc32 _).2 e32 rfl rfl rfl (items := []) rfl run
      have z28 := prepend ha H28 (by rw [H28.memory];exact code) (enc28 _).1 (enc28 _).2 e28 rfl rfl rfl (items := []) rfl z32
      exact z28
    by_cases hn : n = 0
    · subst n
      rw [ite_eq_right (by simp)] at H34
      apply finish he ha H34.self (by rw [H34.memory];exact code) (enc34 _) (enc36 _)
      rw [H34.memory];exact after he done
    rw [ite_eq_left hn] at H34
    apply ih pref.next _ (by omega)
    refine ⟨H34.self,by rw [H34.memory];exact code,?_,?_,?_,?_,by rw [H34.memory];exact done⟩
    · rw [r34,r32 _ (by decide),num]
    · rw [r34,r32 _ (by decide),ten]
    · rw [r34,r32 _ (by decide),ptr]
    · rw [r34,v32,cnt]
      unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ 1

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory


  have value : e.cpu.regs.get .rdi = addr a.value := ha.2.argValues 0 (by simp [argsList])
  have line : e.cpu.regs.get .rsi = addr a.len := ha.2.argValues 1 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s3,e0⟩ : ∃ t, t = step op0 e.cpu := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.value a.num (by rw [value];exact BitVec.add_zero _)
    he.valueFit (by rw [mem,he.numEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr a.value,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,value]
  have ptr3 : s3.regs.get .rsi = addr a.len := by rw [r3 _ (by decide),line]
  have acc3 : accessOf op3 s3 = [⟨false,addr a.len,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op3,readAt,Ea.addr,Ea.offset,ptr3]
  obtain ⟨s6,e3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,v6,r6⟩ := read3 H3 e3 a.len a.size (by rw [ptr3];exact BitVec.add_zero _) (by unfold Fits;omega) (by rw [mem,he.sizeEq])
  have out : e.cpu.regs.get .rdx = addr (dst a) := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s9,e6⟩ : ∃ t, t = step op6 s6 := ⟨_,rfl⟩
  obtain ⟨H9,v9,r9⟩ := step6 H6 e6
  obtain ⟨s14,e9⟩ : ∃ t, t = step op9 s9 := ⟨_,rfl⟩
  obtain ⟨H14,v14,r14⟩ := step9 H9 e9
  have row : Row e m a (count a) a.num s14 := by
    refine ⟨H14.self,by rw [H14.memory];exact code,?_,v14,?_,?_,?_⟩
    · rw [r14 _ (by decide),r9 _ (by decide),r6 _ (by decide),v3]
    · rw [r14 _ (by decide),v9,r6 _ (by decide),r3 _ (by decide),out]
    · rw [r14 _ (by decide),r9 _ (by decide),v6]
    · rw [H14.memory,mem];exact start _ _
  have w := loop he ha (first he) row he.positive
  have z9 := prepend ha H9 (by rw [H9.memory];exact code) (enc9 _).1 (enc9 _).2 e9 rfl rfl rfl (items := []) rfl w
  have z6 := prepend ha H6 (by rw [H6.memory];exact code) (enc6 _).1 (enc6 _).2 e6 rfl rfl rfl (items := []) rfl z9
  have z3 := prepend ha H3 (by rw [H3.memory];exact code) (enc3 _).1 (enc3 _).2 e3 rfl rfl rfl acc3 z6
  exact prepend ha H0 code (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 z3

private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

private theorem loopAllowed (e : Env) (he : Entry m a) (n : Nat) (le : n ≤ count a) :
    ∀ x ∈ loopData e a n, Allowed e a x := by
  induction n with
  | zero => exact fun _ hx => .inl (List.mem_singleton.mp hx)
  | succ n ih =>
    intro x hx
    rw [loopData] at hx
    have b := bounds he
    have hi : n < count a := by omega
    rcases List.mem_cons.mp hx with rfl|hx
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact inRange (n := count a) (bounds he).1 hi
    · exact ih (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have read : Access a false (addr a.value) :=
    fun _ hj => Or.inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact .inr read
  · exact .inr (fun _ hj => Or.inr (cwWithin he.lenFit (by decide : 0+8 ≤ 8) hj))
  · exact loopAllowed e he _ (Nat.le_refl _) x hx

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




private theorem pathSize (e : Env) (a : Args) (n : Nat) : (loopPath e a n).length ≤ 2 + 6*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loopPath]
    simp only [List.length_cons] <;> omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · have := pathSize e a (count a)
    simp only [trace,stepBound,List.length_cons]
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


  have same (j : Nat) : loopPath e₁ a j = loopPath e₂ a j := by
    induction j with
    | zero => simp only [loopPath,exitPath,hp.1]
    | succ i ih => rw [loopPath,loopPath,ih];simp only [hp.1]
  have data (j : Nat) : loopData e₁ a j = loopData e₂ a j := by
    induction j with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,same,data,hp.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppDigits.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x30000, 0x40000, 0x50000, 0, 1⟩
  let mem : Mem := (mkCodeMem base (imageBytes .minimal)).write 0x40000 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.value)).set .rsi (addr args.len)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have one : count args = 1 := by decide +kernel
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
        rw [bodySize,show length .minimal = 37 from rfl]; bv_omega

      · change ¬(Within 0x30000 8 p ∨ Within 0x40000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x50000 (count args) p)
        rw [one]
        unfold Within
        omega
    · intro p hp
      change Within 0x50000 (count args) p at hp
      rw [one] at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 37 from rfl];bv_omega

end Lantern.X86_64.AppDigits
