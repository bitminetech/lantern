import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.AppLineU64.Program
namespace Lantern.X86_64.AppLineU64

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineU64 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]



def emitPath (e : Env) (a : Args) (n : Nat) (l : Log) :=
  if count a < n+1 then l else (e.base+addr 71,op71) :: (e.base+addr 75,op75) :: l

def loopPath (e : Env) (a : Args) : Nat → Log
  | 0 => exitPath e 86
  | n+1 => (e.base+addr 61,op61) :: (e.base+addr 63,op63) :: (e.base+addr 66,op66) :: (e.base+addr 69,op69) ::
      emitPath e a n ((e.base+addr 80,op80) :: (e.base+addr 84,op84) :: loopPath e a n)

def emitData (a : Args) (n : Nat) (acc : List DataAccess) :=
  if count a < n+1 then acc else ⟨true,addr (dst a+n),1⟩ :: acc

def loopData (e : Env) (a : Args) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => emitData a n (loopData e a n)

def widthLog (e : Env) : Nat → Log → Log
  | 0,l => l
  | n+1,l => (e.base+addr 17,op17) :: (e.base+addr 21,op21) :: (e.base+addr 23,op23) :: (e.base+addr 26,op26) :: (e.base+addr 29,op29) :: widthLog e n l

def tailLog (e : Env) (a : Args) : Log :=
  (e.base+addr 31,op31) :: (e.base+addr 34,op34) :: (e.base+addr 39,op39) :: (e.base+addr 42,op42) :: (e.base+addr 45,op45) ::
  (e.base+addr 49,op49) :: (e.base+addr 52,op52) :: (e.base+addr 55,op55) :: (e.base+addr 58,op58) :: loopPath e a (width a.num)

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) :: (e.base+addr 3,op3) :: (e.base+addr 6,op6) :: (e.base+addr 11,op11) ::
  widthLog e (width a.num) (tailLog e a)

def tailData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr a.value,8⟩ :: ⟨true,addr a.line,8⟩ :: loopData e a (width a.num)

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.value,8⟩ :: ⟨false,addr a.line,8⟩ :: tailData e a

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
    X86.step (op80) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9
        (s.regs.get .r9 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op80) s) :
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
    At e b 6 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op3) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op3,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem op42Write {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op42 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .rdi = addr n) (y : s.regs.get .r9 = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .b b.flags = decide (n < m) := by
  have hh : step op42 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rdi) (s.regs.get .r9) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  all_goals
    simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,x,y,
      Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      beq_eq_false_iff_ne,beq_iff_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
  all_goals
    have hz : addr n - addr m = (0 : Val) ↔ n = m := by
      rw [show addr n - addr m = (0 : Val) ↔ addr n = addr m by bv_omega,← BitVec.toNat_inj,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
    simp only [ne_eq,hz]
    omega

private theorem op26Step {s : Cpu} (h : s.ms = none) :
    X86.step op26 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


private theorem step26 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step op26 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .ne b.flags = decide (s.regs.get .rax ≠ 0#64) := by
  rw [hb,op26Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step op55 s = (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rdx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op55,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem stepDiv (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let d := s.regs.get .rcx
    let s' := X86.step op23 s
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
  have heq : X86.step op23 s =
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
    (h : At e s k mem) (hb : b = step op23 s) {v : Nat} (hv : v < 2^64)
    (num : s.regs.get .rax = addr v) (zero : s.regs.get .rdx = 0) (ten : s.regs.get .rcx = 10) :
    At e b (k+3) mem ∧ b.regs.get .rax = addr (v/10) ∧ b.regs.get .rdx = addr (v%10) ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,mem',pc,df,fp,q,r,keep⟩ := stepDiv s h.live zero (by rw [ten];decide)
  refine ⟨h.same (len := 3) live pc mem' (fun g ha _ _ _ _ hd _ => keep g ha hd) df fp,?_,?_,keep⟩
  · rw [q,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl
  · rw [r,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl

private theorem step6 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op6 s) :
    At e b (k+5) mem ∧ b.regs.get .rcx = 10 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op6 s = (s.setReg .d .rcx (10)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step11 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op11 s) :
    At e b (k+6) mem ∧ b.regs.get .r9 = 0 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step op11 s = (s.setReg .d .r9 (0)).setRip (s.rip+6) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step34 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op34 s) :
    At e b (k+5) mem ∧ b.regs.get .rdi = 512 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op34 s = (s.setReg .d .rdi (512)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step49 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op49 s) :
    At e b (k+3) mem ∧ b.regs.get .rdx = s.regs.get .r8 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op49 s = (s.setReg .q .rdx (s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step45 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op45 s) :
    At e b (k+4) mem ∧ b.regs.get .rdi = (if Cc.eval .a s.flags then s.regs.get .r9 else s.regs.get .rdi) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op45 s = (s.setReg .q .rdi ((if Cc.eval .a s.flags then s.regs.get .r9 else s.regs.get .rdi))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step17 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op17 s) :
    At e b (k+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 + 1 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step op17 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + 1)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step39 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op39 s) :
    At e b (k+3) mem ∧ b.regs.get .rdi = s.regs.get .rdi - s.regs.get .r8 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step op39 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdi) (s.regs.get .r8) s.flags)).setReg .q .rdi (s.regs.get .rdi - s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step52 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op52 s) :
    At e b (k+3) mem ∧ b.regs.get .rdx = s.regs.get .rdx + s.regs.get .rdi ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op52 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (s.regs.get .rdi) s.flags)).setReg .q .rdx (s.regs.get .rdx + s.regs.get .rdi)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step58 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op58 s) :
    At e b (k+3) mem ∧ b.regs.get .r8 = s.regs.get .r8 + s.regs.get .rsi ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step op58 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rsi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rsi)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step71 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op71 s) :
    At e b (k+4) mem ∧ b.regs.get .rdx = s.regs.get .rdx + 48 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op71 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (48) s.flags)).setReg .q .rdx (s.regs.get .rdx + 48)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step21 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op21 s) :
    At e b (k+2) mem ∧ b.regs.get .rdx = 0 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step op21 s = ({ s.setReg .d .rdx 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+2) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem op75Step {s : Cpu} (h : s.ms = none) :
    X86.step op75 s = (s.writeMem .b (s.regs.get .r8 + s.regs.get .r9 + 7#64)
      (s.getReg .b .rdx)).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem,show Scale.s1.toVal = 1 from rfl] <;> rfl


variable {e : Env} {m : Memory} {a : Args}

private theorem widthLoop (ha : admitted e m a) {s17 : Cpu} {mem : Mem} {i n v : Nat}
    (code : bytesLoaded (imageBytes a.preset) e.base mem) (H17 : At e s17 17 mem)
    (hv : v < 2^64) (num : s17.regs.get .rax = addr v) (ten : s17.regs.get .rcx = 10)
    (cnt : s17.regs.get .r9 = addr n) (eq : width v = i) :
    ∃ t, At e t 31 mem ∧ t.regs.get .r9 = addr (n+i) ∧ t.regs.get .rcx = 10 ∧
      (∀ j, j = .r8 ∨ j = .rdi ∨ j = .rsi → t.regs.get j = s17.regs.get j) ∧
      ∀ l acc, Runs e m a t l acc → Runs e m a s17 (widthLog e i l) acc := by
  induction i generalizing n v s17 with
  | zero => have := positive v;omega
  | succ i ih =>
    obtain ⟨s21,e17⟩ : ∃ t, t = step op17 s17 := ⟨_,rfl⟩
    obtain ⟨H21,v21,r21⟩ := step17 H17 e17
    obtain ⟨s23,e21⟩ : ∃ t, t = step op21 s21 := ⟨_,rfl⟩
    obtain ⟨H23,v23,r23⟩ := step21 H21 e21
    obtain ⟨s26,e23⟩ : ∃ t, t = step op23 s23 := ⟨_,rfl⟩
    obtain ⟨H26,v26,_,r26⟩ := divWrite H23 e23 hv (by rw [r23 _ (by decide),r21 _ (by decide),num]) v23 (by rw [r23 _ (by decide),r21 _ (by decide),ten])
    obtain ⟨s29,e26⟩ : ∃ t, t = step op26 s26 := ⟨_,rfl⟩
    obtain ⟨H29,r29,flag⟩ := step26 H26 e26
    obtain ⟨s31,e29⟩ : ∃ t, t = step op29 s29 := ⟨_,rfl⟩
    have cond : Cc.eval .ne s29.flags = decide (v/10 ≠ 0) := by
      rw [flag,v26]
      have eq : addr (v/10) = 0#64 ↔ v/10 = 0 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v/10 < 2^64)];rfl
      simp only [ne_eq,eq]
    obtain ⟨J,r31⟩ := jump (j := 17) H29.self (by rw [H29.memory];exact code)
      .ne (-14) e29 _ cond (by decide) (by unfold length;decide)
    rw [H29.memory] at J
    have keep (j : GPR) (hj : j = .r8 ∨ j = .rdi ∨ j = .rsi) :
        s31.regs.get j = s17.regs.get j := by
      rcases hj with rfl|rfl|rfl <;> rw [r31,r29,r26 _ (by decide) (by decide),r23 _ (by decide),r21 _ (by decide)]
    have divisor : s31.regs.get .rcx = 10 := by
      rw [r31,r29,r26 _ (by decide) (by decide),r23 _ (by decide),r21 _ (by decide),ten]
    have next : s31.regs.get .r9 = addr (n+1) := by
      rw [r31,r29,r26 _ (by decide) (by decide),r23 _ (by decide),v21,cnt]
      unfold addr;rw [BitVec.ofNat_add];rfl
    have pre (l acc) (r : Runs e m a s31 (widthLog e i l) acc) : Runs e m a s17 (widthLog e (i+1) l) acc := by
      have z29 := prepend ha H29 (by rw [H29.memory];exact code) (enc29 _).1 (enc29 _).2 e29 rfl rfl rfl (items := []) rfl r
      have z26 := prepend ha H26 (by rw [H26.memory];exact code) (enc26 _).1 (enc26 _).2 e26 rfl rfl rfl (items := []) rfl z29
      have z23 := prepend ha H23 (by rw [H23.memory];exact code) (enc23 _).1 (enc23 _).2 e23 rfl rfl rfl (items := []) rfl z26
      have z21 := prepend ha H21 (by rw [H21.memory];exact code) (enc21 _).1 (enc21 _).2 e21 rfl rfl rfl (items := []) rfl z23
      have z17 := prepend ha H17 (by rw [H17.memory];exact code) (enc17 _).1 (enc17 _).2 e17 rfl rfl rfl (items := []) rfl z21
      exact z17
    rw [divide] at eq
    by_cases z : v/10 = 0
    · rw [ite_eq_left z] at eq
      rw [ite_eq_right (by simp [z])] at J
      have hz : i = 0 := by omega
      subst i
      exact ⟨s31,J,next,divisor,keep,pre⟩
    · rw [ite_eq_right z] at eq
      rw [ite_eq_left z] at J
      obtain ⟨t,ht,ct,dt,rest,run⟩ := ih J (by omega : v/10 < 2^64) (by rw [r31,r29,v26])
        divisor next (by omega)
      refine ⟨t,ht,by rw [ct];congr 1;omega,dt,fun j hj => (rest j hj).trans (keep j hj),?_⟩
      exact fun l acc r => pre l acc (run l acc r)

private structure Row (e : Env) (m : Memory) (a : Args) (n v : Nat) (s : Cpu) : Prop where
  live : At e s 61 s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  num : s.regs.get .rax = addr v
  ten : s.regs.get .rcx = 10
  ptr : s.regs.get .r8 = addr (a.line+a.used)
  left : s.regs.get .r9 = addr n
  size : s.regs.get .rdi = addr (count a)
  done : Progress m a s.mem.read n

private theorem digitCase (he : Entry m a) (ha : admitted e m a)
    {s61 : Cpu} {n v : Nat} (pref : Prefix a (n+1) v) (h : Row e m a (n+1) v s61) :
    ∃ t, At e t 80 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧
      t.regs.get .rax = addr (v/10) ∧ t.regs.get .rcx = 10 ∧
      t.regs.get .r8 = addr (a.line+a.used) ∧ t.regs.get .r9 = addr (n+1) ∧
      t.regs.get .rdi = addr (count a) ∧ Progress m a t.mem.read n ∧
      ∀ l acc, Runs e m a t l acc → Runs e m a s61
        ((e.base+addr 61,op61) :: (e.base+addr 63,op63) :: (e.base+addr 66,op66) :: (e.base+addr 69,op69) :: emitPath e a n l) (emitData a n acc) := by
  have H61 := h.live
  have code := h.code
  have := bounds he
  have le := pref.le
  obtain ⟨s63,e61⟩ : ∃ t, t = step op61 s61 := ⟨_,rfl⟩
  obtain ⟨H63,v63,r63⟩ := step21 H61 e61
  obtain ⟨s66,e63⟩ : ∃ t, t = step op63 s63 := ⟨_,rfl⟩
  obtain ⟨H66,v66,d66,r66⟩ := divWrite H63 e63 pref.bound (by rw [r63 _ (by decide),h.num]) v63 (by rw [r63 _ (by decide),h.ten])
  obtain ⟨s69,e66⟩ : ∃ t, t = step op66 s66 := ⟨_,rfl⟩
  obtain ⟨H69,r69,_,flag⟩ := op42Write H66 e66 (by omega : count a < 2^64) (by omega : n+1 < 2^64)
    (by rw [r66 _ (by decide) (by decide),r63 _ (by decide),h.size])
    (by rw [r66 _ (by decide) (by decide),r63 _ (by decide),h.left])
  obtain ⟨s71,e69⟩ : ∃ t, t = step op69 s69 := ⟨_,rfl⟩
  obtain ⟨H71,r71⟩ := jump (j := 80) H69.self (by rw [H69.memory];exact code) .b 9 e69 _ flag
    (by decide) (by unfold length;decide)
  rw [H69.memory] at H71
  have num : s71.regs.get .rax = addr (v/10) := by rw [r71,r69,v66]
  have ten : s71.regs.get .rcx = 10 := by rw [r71,r69,r66 _ (by decide) (by decide),r63 _ (by decide),h.ten]
  have ptr : s71.regs.get .r8 = addr (a.line+a.used) := by rw [r71,r69,r66 _ (by decide) (by decide),r63 _ (by decide),h.ptr]
  have cnt : s71.regs.get .r9 = addr (n+1) := by rw [r71,r69,r66 _ (by decide) (by decide),r63 _ (by decide),h.left]
  have sz : s71.regs.get .rdi = addr (count a) := by rw [r71,r69,r66 _ (by decide) (by decide),r63 _ (by decide),h.size]
  have pre (l acc) (r : Runs e m a s71 l acc) : Runs e m a s61 ((e.base+addr 61,op61) :: (e.base+addr 63,op63) :: (e.base+addr 66,op66) :: (e.base+addr 69,op69) :: l) acc := by
    have z69 := prepend ha H69 (by rw [H69.memory];exact code) (enc69 _).1 (enc69 _).2 e69 rfl rfl rfl (items := []) rfl r
    have z66 := prepend ha H66 (by rw [H66.memory];exact code) (enc66 _).1 (enc66 _).2 e66 rfl rfl rfl (items := []) rfl z69
    have z63 := prepend ha H63 (by rw [H63.memory];exact code) (enc63 _).1 (enc63 _).2 e63 rfl rfl rfl (items := []) rfl z66
    have z61 := prepend ha H61 (by rw [H61.memory];exact code) (enc61 _).1 (enc61 _).2 e61 rfl rfl rfl (items := []) rfl z63
    exact z61
  by_cases no : count a < n+1
  · rw [ite_eq_left no] at H71
    refine ⟨s71,H71.self,by rw [H71.memory];exact code,num,ten,ptr,cnt,sz,?_,?_⟩
    · rw [H71.memory];exact skip h.done (by omega)
    · intro l acc r;rw [emitPath,emitData,ite_eq_left no,ite_eq_left no];exact pre l acc r
  rw [ite_eq_right no] at H71
  have hi : n < count a := by omega
  obtain ⟨s75,e71⟩ : ∃ t, t = step op71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,v75,r75⟩ := step71 H71 e71
  obtain ⟨s80,e75⟩ : ∃ t, t = step op75 s75 := ⟨_,rfl⟩
  have B : At e s80 80 s80.mem := by
    rw [e75,op75Step H75.live]
    exact ⟨H75.live,by rw [Cpu.setRip_rip,H75.pc,BitVec.add_assoc];rfl,rfl,H75.regs,H75.direction,H75.fp⟩
  have loc : s75.regs.get .r8 + s75.regs.get .r9 + 7#64 = addr (dst a+n) := by
    rw [r75 _ (by decide),r75 _ (by decide),ptr,cnt,show 7#64 = addr 7 from rfl,← BitVec.ofNat_add,
      ← BitVec.ofNat_add,show a.line+a.used+(n+1)+7 = dst a+n by unfold dst;omega]
  have value : s75.regs.get .rdx = addr (v%10+48) := by
    rw [v75,r71,r69,d66];unfold addr;rw [BitVec.ofNat_add];rfl
  have bm : s80.mem = s61.mem.writeSize .b (addr (dst a+n)) (addr (v%10+48) &&& Size.b.mask) := by
    rw [e75,op75Step H75.live,loc]
    simp [Cpu.setRip,Cpu.writeMem,Cpu.getReg,Value.trunc,value,H75.memory]
  have mask : (addr (v%10+48) &&& Size.b.mask).setWidth 8 = digit a.num n := by
    rw [← pref.last]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_and,
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have outside : ∀ q, q ≠ addr (dst a+n) → s80.mem.read q = s61.mem.read q := by
    intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
    intro i hi;rw [show i = 0 by omega];simpa using ne
  have done : Progress m a s80.mem.read n := by
    apply advance he h.done hi _ outside
    rw [bm]
    simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,mask]
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by have := bounds he;omega) hi)
  have img : bytesLoaded (imageBytes a.preset) e.base s80.mem := by
    refine ⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    rw [outside (e.base + addr j.val) (fun eq => ha.2.dataApart _ (by rw [eq];exact hw) inCode)]
    exact (code.2 j).2
  refine ⟨s80,B,img,?_,?_,?_,?_,?_,done,?_⟩
  · rw [e75,op75Step H75.live];exact (r75 .rax (by decide)).trans num
  · rw [e75,op75Step H75.live];exact (r75 .rcx (by decide)).trans ten
  · rw [e75,op75Step H75.live];exact (r75 .r8 (by decide)).trans ptr
  · rw [e75,op75Step H75.live];exact (r75 .r9 (by decide)).trans cnt
  · rw [e75,op75Step H75.live];exact (r75 .rdi (by decide)).trans sz
  intro l acc r
  rw [emitPath,emitData,ite_eq_right no,ite_eq_right no]
  apply pre
  have wr : accessOf op75 s75 = [⟨true,addr (dst a+n),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op75,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,loc]
  have z75 := prepend ha H75 (by rw [H75.memory];exact code) (enc75 _).1 (enc75 _).2 e75 rfl rfl rfl wr r
  have z71 := prepend ha H71 (by rw [H71.memory];exact code) (enc71 _).1 (enc71 _).2 e71 rfl rfl rfl (items := []) rfl z75
  exact z71

private theorem loop (he : Entry m a) (ha : admitted e m a) {s61 : Cpu} {n v : Nat}
    (pref : Prefix a n v) (h : Row e m a n v s61) : Runs e m a s61 (loopPath e a n) (loopData e a n) := by
  induction n generalizing v s61 with
  | zero => have := positive v;have := pref.size;omega
  | succ n ih =>
    obtain ⟨s80,H80,code,num,ten,ptr,cnt,sz,done,pre⟩ := digitCase he ha pref h
    obtain ⟨s84,e80⟩ : ∃ t, t = step op80 s80 := ⟨_,rfl⟩
    obtain ⟨H84,v84,flag,r84⟩ := decCountWrite H80 e80
    obtain ⟨s86,e84⟩ : ∃ t, t = step op84 s84 := ⟨_,rfl⟩
    have le := pref.le
    have := bounds he
    have neq : Cc.eval .ne s84.flags = decide (n ≠ 0) := by
      rw [flag,cnt]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h hz;apply h;rw [hz];rfl
      · intro h eq
        have hc := congrArg BitVec.toNat eq
        change (n+1) % 2^64 = 1 at hc
        omega
    obtain ⟨H86,r86⟩ := jump (j := 61) H84.self (by rw [H84.memory];exact code) .ne (-25) e84 _ neq
      (by decide) (by unfold length;decide)
    rw [H84.memory] at H86
    suffices run : Runs e m a s86 (loopPath e a n) (loopData e a n) by
      apply pre
      have z84 := prepend ha H84 (by rw [H84.memory];exact code) (enc84 _).1 (enc84 _).2 e84 rfl rfl rfl (items := []) rfl run
      have z80 := prepend ha H80 (by rw [H80.memory];exact code) (enc80 _).1 (enc80 _).2 e80 rfl rfl rfl (items := []) rfl z84
      exact z80
    by_cases hn : n = 0
    · subst n
      rw [ite_eq_right (by simp)] at H86
      apply finish he ha H86.self (by rw [H86.memory];exact code) (enc86 _) (enc88 _)
      rw [H86.memory];exact after he done
    rw [ite_eq_left hn] at H86
    apply ih (pref.next (by omega))
    refine ⟨H86.self,by rw [H86.memory];exact code,?_,?_,?_,?_,?_,by rw [H86.memory];exact done⟩
    · rw [r86,r84 _ (by decide),num]
    · rw [r86,r84 _ (by decide),ten]
    · rw [r86,r84 _ (by decide),ptr]
    · rw [r86,v84,cnt]
      unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ 1
    · rw [r86,r84 _ (by decide),sz]

private theorem setup (he : Entry m a) (ha : admitted e m a) {s31 : Cpu}
    (code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem) (H31 : At e s31 31 e.cpu.mem)
    (ptr : s31.regs.get .rdi = addr a.value) (line : s31.regs.get .rsi = addr a.line)
    (len : s31.regs.get .r8 = addr a.used) (cap : s31.regs.get .r9 = addr (width a.num))
    (ten : s31.regs.get .rcx = 10) : Runs e m a s31 (tailLog e a) (tailData e a) := by
  have bd := bounds he
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have acc31 : accessOf op31 s31 = [⟨false,addr a.value,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op31,op0,readAt,Ea.addr,Ea.offset,ptr]
  obtain ⟨s34,e31⟩ : ∃ t, t = step op31 s31 := ⟨_,rfl⟩
  obtain ⟨H34,v34,r34⟩ := read0 H31 e31 a.value a.num (by rw [ptr];exact BitVec.add_zero _) he.valueFit (by rw [mem,he.numEq])
  obtain ⟨s39,e34⟩ : ∃ t, t = step op34 s34 := ⟨_,rfl⟩
  obtain ⟨H39,v39,r39⟩ := step34 H34 e34
  obtain ⟨s42,e39⟩ : ∃ t, t = step op39 s39 := ⟨_,rfl⟩
  obtain ⟨H42,v42,r42⟩ := step39 H39 e39
  have room : s42.regs.get .rdi = addr (512-a.used) := by
    rw [v42,v39,r39 _ (by decide),r34 _ (by decide),len]
    unfold addr
    have eq : (512 : Val) = BitVec.ofNat 64 (512-a.used) + BitVec.ofNat 64 a.used := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega : a.used ≤ 512)];rfl
    rw [eq,BitVec.add_sub_cancel]
  have cap42 : s42.regs.get .r9 = addr (width a.num) := by
    rw [r42 _ (by decide),r39 _ (by decide),r34 _ (by decide),cap]
  obtain ⟨s45,e42⟩ : ∃ t, t = step op42 s42 := ⟨_,rfl⟩
  obtain ⟨H45,r45,flag,_⟩ := op42Write H42 e42 (by omega) (by omega) room cap42
  obtain ⟨s49,e45⟩ : ∃ t, t = step op45 s45 := ⟨_,rfl⟩
  obtain ⟨H49,v49,r49⟩ := step45 H45 e45
  have used : s49.regs.get .r8 = addr a.used := by
    rw [r49 _ (by decide),r45,r42 _ (by decide),r39 _ (by decide),r34 _ (by decide),len]
  have amount : s49.regs.get .rdi = addr (count a) := by
    rw [v49,flag,r45,cap42,room,count]
    simp only [decide_eq_true_eq]
    split <;> congr 1 <;> omega
  obtain ⟨s52,e49⟩ : ∃ t, t = step op49 s49 := ⟨_,rfl⟩
  obtain ⟨H52,v52,r52⟩ := step49 H49 e49
  obtain ⟨s55,e52⟩ : ∃ t, t = step op52 s52 := ⟨_,rfl⟩
  obtain ⟨H55,v55,r55⟩ := step52 H52 e52
  have loc : s55.regs.get .rsi = addr a.line := by
    rw [r55 _ (by decide),r52 _ (by decide),r49 _ (by decide),r45,r42 _ (by decide),r39 _ (by decide),r34 _ (by decide),line]
  have val : s55.regs.get .rdx = addr (total a) := by
    rw [v55,v52,r52 _ (by decide),used,amount,← BitVec.ofNat_add];rfl
  obtain ⟨s58,e55⟩ : ∃ s, s = step op55 s55 := ⟨_,rfl⟩
  let buf := e.cpu.mem.writeSize .q (addr a.line) (addr (total a))
  have H58 : At e s58 58 buf := by
    rw [e55,wordStep H55.live,loc,val]
    refine ⟨H55.live,by rw [Cpu.setRip_rip,H55.pc,BitVec.add_assoc];rfl,?_,H55.regs,H55.direction,H55.fp⟩
    change s55.mem.writeSize _ _ _ = _
    rw [H55.memory]
  have r58 : s58.regs = s55.regs := by rw [e55,wordStep H55.live];rfl
  have acc55 : accessOf op55 s55 = [⟨true,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op55,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.line (total a) (by unfold Fits;omega)
    (by omega) (fun _ hp => .inl hp)
  obtain ⟨s61,e58⟩ : ∃ t, t = step op58 s58 := ⟨_,rfl⟩
  obtain ⟨H61,v61,r61⟩ := step58 H58 e58
  have ready : Row e m a (width a.num) a.num s61 := by
    refine ⟨H61.self,by rw [H61.memory];exact img,?_,?_,?_,?_,?_,?_⟩
    · rw [r61 _ (by decide),r58,r55 _ (by decide),r52 _ (by decide),r49 _ (by decide),r45,
        r42 _ (by decide),r39 _ (by decide),v34]
    · rw [r61 _ (by decide),r58,r55 _ (by decide),r52 _ (by decide),r49 _ (by decide),r45,
        r42 _ (by decide),r39 _ (by decide),r34 _ (by decide),ten]
    · rw [v61,r58,loc,r55 _ (by decide),r52 _ (by decide),used,BitVec.add_comm,← BitVec.ofNat_add]
    · rw [r61 _ (by decide),r58,r55 _ (by decide),r52 _ (by decide),r49 _ (by decide),r45,cap42]
    · rw [r61 _ (by decide),r58,r55 _ (by decide),r52 _ (by decide),amount]
    · rw [H61.memory,← mem];exact start w
  have run := loop he ha (first he) ready
  have z58 := prepend ha H58 (by rw [H58.memory];exact img) (enc58 _).1 (enc58 _).2 e58 rfl rfl rfl (items := []) rfl run
  have z55 := prepend ha H55 (by rw [H55.memory];exact code) (enc55 _).1 (enc55 _).2 e55 rfl rfl rfl acc55 z58
  have z52 := prepend ha H52 (by rw [H52.memory];exact code) (enc52 _).1 (enc52 _).2 e52 rfl rfl rfl (items := []) rfl z55
  have z49 := prepend ha H49 (by rw [H49.memory];exact code) (enc49 _).1 (enc49 _).2 e49 rfl rfl rfl (items := []) rfl z52
  have z45 := prepend ha H45 (by rw [H45.memory];exact code) (enc45 _).1 (enc45 _).2 e45 rfl rfl rfl (items := []) rfl z49
  have z42 := prepend ha H42 (by rw [H42.memory];exact code) (enc42 _).1 (enc42 _).2 e42 rfl rfl rfl (items := []) rfl z45
  have z39 := prepend ha H39 (by rw [H39.memory];exact code) (enc39 _).1 (enc39 _).2 e39 rfl rfl rfl (items := []) rfl z42
  have z34 := prepend ha H34 (by rw [H34.memory];exact code) (enc34 _).1 (enc34 _).2 e34 rfl rfl rfl (items := []) rfl z39
  have z31 := prepend ha H31 (by rw [H31.memory];exact code) (enc31 _).1 (enc31 _).2 e31 rfl rfl rfl acc31 z34
  exact z31
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory


  have value : e.cpu.regs.get .rdi = addr a.value := ha.2.argValues 0 (by simp [argsList])
  have line : e.cpu.regs.get .rsi = addr a.line := ha.2.argValues 1 (by simp [argsList])
  have bd := bounds he
  obtain ⟨s3,e0⟩ : ∃ t, t = step op0 e.cpu := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 a.value a.num (by rw [value];exact BitVec.add_zero _)
    he.valueFit (by rw [mem,he.numEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr a.value,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,value]
  have ptr3 : s3.regs.get .rsi = addr a.line := by rw [r3 _ (by decide),line]
  have acc3 : accessOf op3 s3 = [⟨false,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op3,readAt,Ea.addr,Ea.offset,ptr3]
  obtain ⟨s6,e3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,v6,r6⟩ := read3 H3 e3 a.line a.used (by rw [ptr3];exact BitVec.add_zero _) (by unfold Fits;omega) (by rw [mem,he.usedEq])
  obtain ⟨s11,e6⟩ : ∃ t, t = step op6 s6 := ⟨_,rfl⟩
  obtain ⟨H11,v11,r11⟩ := step6 H6 e6
  obtain ⟨s17,e11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H17,v17,r17⟩ := step11 H11 e11
  obtain ⟨s31,H31,cap,ten,keep,pre⟩ := widthLoop ha code H17 (by omega : a.num < 2^64)
    (by rw [r17 _ (by decide),r11 _ (by decide),r6 _ (by decide),v3])
    (by rw [r17 _ (by decide),v11]) (n := 0) v17 rfl
  rw [Nat.zero_add] at cap
  have run := setup he ha code H31
    (by rw [keep _ (by simp),r17 _ (by decide),r11 _ (by decide),r6 _ (by decide),r3 _ (by decide),value])
    (by rw [keep _ (by simp),r17 _ (by decide),r11 _ (by decide),r6 _ (by decide),ptr3])
    (by rw [keep _ (by simp),r17 _ (by decide),r11 _ (by decide),v6]) cap ten
  have tail := pre _ _ run
  have z11 := prepend ha H11 (by rw [H11.memory];exact code) (enc11 _).1 (enc11 _).2 e11 rfl rfl rfl (items := []) rfl tail
  have z6 := prepend ha H6 (by rw [H6.memory];exact code) (enc6 _).1 (enc6 _).2 e6 rfl rfl rfl (items := []) rfl z11
  have z3 := prepend ha H3 (by rw [H3.memory];exact code) (enc3 _).1 (enc3 _).2 e3 rfl rfl rfl acc3 z6
  have z0 := prepend ha H0 (by rw [H0.memory];exact code) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 z3
  exact z0
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

private theorem loopAllowed (e : Env) (he : Entry m a) (n : Nat) :
    ∀ x ∈ loopData e a n, Allowed e a x := by
  induction n with
  | zero => exact fun _ hx => .inl (List.mem_singleton.mp hx)
  | succ n ih =>
    intro x hx
    rw [loopData,emitData] at hx
    split at hx
    · exact ih x hx
    have b := bounds he
    have hi : n < count a := by omega
    rcases List.mem_cons.mp hx with rfl|hx
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact Or.inr (inRange (by omega) hi)
    · exact ih x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have b := bounds he
  have read : Access a false (addr a.value) :=
    fun _ hj => Or.inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)
  have store : Access a true (addr a.line) :=
    fun _ hj => Or.inl (cwWithin (show Fits a.line 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj)
  intro x hx
  simp only [accesses,tailData,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|rfl|hx
  · exact .inr read
  · exact .inr (fun _ hj => Or.inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj))
  · exact .inr read
  · exact .inr store
  · exact loopAllowed e he _ x hx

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




private theorem pathSize (e : Env) (a : Args) (n : Nat) : (loopPath e a n).length ≤ 2 + 8*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loopPath,emitPath]
    split <;> simp only [List.length_cons] <;> omega

private theorem widthSize (e : Env) (n : Nat) (l : Log) : (widthLog e n l).length = 5*n+l.length := by
  induction n with
  | zero => simp [widthLog]
  | succ n ih => rw [widthLog];simp only [List.length_cons,ih];omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · have := pathSize e a (width a.num)
    simp only [trace,tailLog,widthSize,stepBound,List.length_cons]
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
    | succ i ih => rw [loopPath,loopPath,ih];simp only [emitPath,hp.1]
  have data (j : Nat) : loopData e₁ a j = loopData e₂ a j := by
    induction j with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  have sameW (n : Nat) : widthLog e₁ n (tailLog e₁ a) = widthLog e₂ n (tailLog e₂ a) := by
    induction n with
    | zero => simp only [widthLog,tailLog,same,hp.1]
    | succ n ih => rw [widthLog,widthLog,ih];simp only [hp.1]
  simp only [trace,accesses,tailData,sameW,data,hp.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppLineU64.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x30000, 0x40000, 0, 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.value)).set .rsi (addr args.line)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 89 from rfl]; bv_omega

      · change ¬(Within 0x30000 8 p ∨ Within 0x40000 520 p)
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p ∨ Within 0x40008 (count args) p)
        rw [one]
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p ∨ Within 0x40008 (count args) p at hp
      rw [one] at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 89 from rfl];bv_omega

end Lantern.X86_64.AppLineU64
