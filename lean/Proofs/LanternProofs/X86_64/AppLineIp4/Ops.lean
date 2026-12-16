import LanternProofs.X86_64.AppLineIp4.Steps

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi _
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]



theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {k : Nat} (h : At e s k s.mem) (code : bytesLoaded (imageBytes) e.base s.mem)
    (op : Enc k zeroStatus) (ret : Enc (k+2) returnInstr)
    (ok : Post m a 0 s.mem.read) : Runs e m a s (exitPath e k) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨H,v,_⟩ := i66Write h ht
  have tail := done he ha _ ret.1 ret.2 t H code (by rw [v];exact ok)
  exact prepend ha h code op.1 op.2 ht rfl rfl rfl (items := []) rfl tail

theorem jump {e : Env} {s t : Cpu} {i j : Nat}
    (h : At e s i s.mem) (code : bytesLoaded (imageBytes) e.base s.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,2⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+2) + off = addr j) (bound : j < 101) :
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


theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h


theorem read3 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (i0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (i0) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem stepDiv (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let d := s.regs.get .rcx
    let s' := X86.step i43 s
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
  have heq : X86.step i43 s =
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

theorem divWrite {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i43 s) {v : Nat} (hv : v < 2^64)
    (num : s.regs.get .rax = addr v) (zero : s.regs.get .rdx = 0) (ten : s.regs.get .rcx = 10) :
    At e b (k+3) mem ∧ b.regs.get .rax = addr (v/10) ∧ b.regs.get .rdx = addr (v%10) ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,mem',pc,df,fp,q,r,keep⟩ := stepDiv s h.live zero (by rw [ten];decide)
  refine ⟨h.same (len := 3) live pc mem' (fun g ha _ _ _ _ hd _ => keep g ha hd) df fp,?_,?_,keep⟩
  · rw [q,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl
  · rw [r,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl

theorem step3 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i3 s) :
    At e b (k+5) mem ∧ b.regs.get .rcx = 10 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step i3 s = (s.setReg .d .rcx (10)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step8 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i8 s) :
    At e b (k+6) mem ∧ b.regs.get .r9 = 0 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step i8 s = (s.setReg .d .r9 (0)).setRip (s.rip+6) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step23 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i23 s) :
    At e b (k+6) mem ∧ b.regs.get .r10 = 0 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step i23 s = (s.setReg .d .r10 (0)).setRip (s.rip+6) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step35 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i35 s) :
    At e b (k+6) mem ∧ b.regs.get .r10 = 46 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step i35 s = (s.setReg .d .r10 (46)).setRip (s.rip+6) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step19 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i19 s) :
    At e b (k+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 + 1 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step i19 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + 1)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step76 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i76 s) :
    At e b (k+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + 1 ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step i76 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (1) s.flags)).setReg .q .r8 (s.regs.get .r8 + 1)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step46 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i46 s) :
    At e b (k+4) mem ∧ b.regs.get .rdx = s.regs.get .rdx + 48 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step i46 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (48) s.flags)).setReg .q .rdx (s.regs.get .rdx + 48)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step41 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i41 s) :
    At e b (k+2) mem ∧ b.regs.get .rdx = 0 ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have hh : step i41 s = ({ s.setReg .d .rdx 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+2) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = (s.writeMem .b (s.regs.get .rsi + s.regs.get .r8 + 8#64)
      (s.getReg .b .r10)).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,Cpu.writeMem,show Scale.s1.toVal = 1 from rfl] <;> rfl


theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

theorem below (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp only [ccBelow, BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem aboveEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .ae (Flags.sub .q (addr x) (addr y) f) = decide (y ≤ x) := by
  change (!Cc.eval .b _) = _
  rw [below _ _ hx hy]
  by_cases h : x < y <;> simp [h] <;> omega


theorem wordStep {s : Cpu} (h : s.ms = none) :
    step i95 s = (s.writeMem .q (s.regs.get .rsi) (s.regs.get .r8)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl

theorem step54 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i54 s) :
    At e b (k+3) mem ∧ b.regs.get .r10 = s.regs.get .r10 + s.regs.get .rdx ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step i54 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdx) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


theorem step57 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step i57 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .ne b.flags = decide (s.regs.get .rax ≠ 0#64) := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step i84 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]


theorem step84 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step i84 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ 0#64) := by
  rw [hb,i84Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

theorem cmp29 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i29 s) :
    At e b (k+4) mem ∧ b.regs = s.regs ∧
    b.flags = Flags.sub .q (s.regs.get .r9) 4 s.flags := by
  have hh : step i29 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) 4 s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

theorem cmp62 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i62 s) :
    At e b (k+7) mem ∧ b.regs = s.regs ∧
    b.flags = Flags.sub .q (s.regs.get .r8) 512 s.flags := by
  have hh : step i62 s = (s.setFlags (Flags.sub .q (s.regs.get .r8) 512 s.flags)).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

theorem cmp89 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i89 s) :
    At e b (k+4) mem ∧ b.regs = s.regs ∧
    b.flags = Flags.sub .q (s.regs.get .r9) 4 s.flags := by
  have hh : step i89 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) 4 s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl
  rw [hb,hh]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

theorem step50 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i50 s) :
    At e b (k+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 <<< 8 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,show i50 = shift .shl .r10 8 from rfl,shlStep _ _ _ 8 h.live rfl (by decide)]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step80 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step i80 s) :
    At e b (k+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 >>> 8 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,show i80 = shift .shr .r10 8 from rfl,shrStep _ _ _ 8 h.live rfl (by decide)]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .rdi + s.regs.get .r9)).setWidth 64)).setRip (s.rip + 5) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax
    { base := some .rdi, index := some .r9 } 5 rfl
  rw [i14,h']
  simp [Ea.addr,Ea.offset,Scale.toVal,Cpu.setReg,Cpu.setRip,Value.writeView_q]


end Lantern.X86_64.AppLineIp4
