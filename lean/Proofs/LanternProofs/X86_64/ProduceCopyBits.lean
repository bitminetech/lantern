import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.X86_64.lantern_base64url.Loop
import LanternProofs.X86_64.ProduceCopyBits.Program
namespace Lantern.X86_64.ProduceCopyBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceCopyBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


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


private theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h


private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (136) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 7 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdi + addr (136)))).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read7 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 7 mem) (hb : b = step (op7) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 10 mem ∧ b.regs.get .r9 = addr v ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step (op7) s = (s.setReg .q .r9 (s.mem.readSize .q
      (s.regs.get .rdx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op7,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem step10 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op10 s) :
    At e b (k+3) mem ∧ b.regs.get .r10 = 0 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step op10 s = ({ s.setReg .d .r10 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem op13Write {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op13 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .r10 = addr n) (y : s.regs.get .r8 = addr m) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .ae b.flags = decide (m ≤ n) := by
  have hh : step op13 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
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
    try simp only [ne_eq,hz]
    omega

private theorem step18 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op18 s) :
    At e b (k+3) mem ∧ b.regs.get .rax = s.regs.get .r10 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op18 s = (s.setReg .q .rax (s.regs.get .r10)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step34 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op34 s) :
    At e b (k+3) mem ∧ b.regs.get .rcx = s.regs.get .r10 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op34 s = (s.setReg .q .rcx (s.regs.get .r10)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step48 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op48 s) :
    At e b (k+4) mem ∧ b.regs.get .rcx = s.regs.get .r9 + s.regs.get .r10 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op48 s = (s.setReg .q .rcx (s.regs.get .r9 + s.regs.get .r10)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step52 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op52 s) :
    At e b (k+3) mem ∧ b.regs.get .r11 = s.regs.get .rcx ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step op52 s = (s.setReg .q .r11 (s.regs.get .rcx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step70 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op70 s) :
    At e b (k+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 + 1 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step op70 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 + 1)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step76 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op76 s) :
    At e b (k+3) mem ∧ b.regs.get .r9 = s.regs.get .r9 + s.regs.get .r8 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step op76 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .r8) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .r8)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


open Lantern.Proofs.X86_64.lantern_validator_room (shifted)
private theorem step21 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 21 mem) (hb : b = step op21 s) :
    At e b 25 mem ∧ b.regs.get .rax = s.regs.get .rax >>> (3:Nat) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op21 s = shifted s .shr .rax 3 (s.regs.get .rax >>> (3:Nat)) 4 := by
    rw [op21,step_shift_reg_nonzero _ _ _ _ h.live (by decide)]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step55 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 55 mem) (hb : b = step op55 s) :
    At e b 59 mem ∧ b.regs.get .r11 = s.regs.get .r11 >>> (3:Nat) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step op55 s = shifted s .shr .r11 3 (s.regs.get .r11 >>> (3:Nat)) 4 := by
    rw [op55,step_shift_reg_nonzero _ _ _ _ h.live (by decide)]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step37 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 37 mem) (hb : b = step op37 s) :
    At e b 41 mem ∧ b.regs.get .rcx = s.regs.get .rcx &&& 7 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op37 s = ({ s.setReg .q .rcx (s.regs.get .rcx &&& 7) with
      flags := Flags.logic .q (s.regs.get .rcx &&& 7) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step44 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 44 mem) (hb : b = step op44 s) :
    At e b 48 mem ∧ b.regs.get .rax = s.regs.get .rax &&& 1 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op44 s = ({ s.setReg .q .rax (s.regs.get .rax &&& 1) with
      flags := Flags.logic .q (s.regs.get .rax &&& 1) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem wordStep {s : Cpu} (h : s.ms = none) :
    step op79 s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .r9)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op79,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem step25 {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step op25 s) :
    At e b (k+9) mem ∧ b.regs.get .rax = (s.mem.read (s.regs.get .rdi + s.regs.get .rax + 152)).zeroExtend 64 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op25 s = (s.setReg .q .rax ((s.mem.read (s.regs.get .rdi + s.regs.get .rax + 152)).zeroExtend 64)).setRip (s.rip+9) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,
      Mem.readSize,Mem.readN,Size.bytes]
    have z : ∀ x : BitVec 8, Value.zext .b (x.setWidth 64) = x.zeroExtend 64 := by decide
    rw [z]
  rw [hb,hh]
  refine ⟨h.same (len := 9) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private def count41 (s : Cpu) (n : Nat) :=
  if n = 0 then (s.setReg .q .rax (s.regs.get .rax)).setRip (s.rip+3)
  else shifted s .shr .rax n (s.regs.get .rax >>> n) 3

private theorem dynamic41Step (s : Cpu) (h : s.ms = none) :
    step op41 s = count41 s ((s.regs.get .rcx).toNat % 64) := by
  let bits := (s.getReg .b .rcx).setWidth 8
  have eq : Flags.shiftCount .q bits = (s.regs.get .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have same : step op41 s = step ⟨.shift .shr .q (.reg .rax) (.imm8 bits),3⟩ s := by
    simp [op41, step, bits, h]
  rw [same,← eq,count41]
  split
  next hz =>
    rw [step_shift_reg_zero _ _ _ _ h hz]
    simp only [getReg_q,trunc_q,Value.writeView,BitVec.ushiftRight_zero]
    rfl
  next hn =>
    rw [step_shift_reg_nonzero _ _ _ _ h hn]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl

private theorem step41 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 41 mem) (hb : b = step op41 s) :
    At e b 44 mem ∧ b.regs.get .rax = s.regs.get .rax >>> ((s.regs.get .rcx).toNat % 64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op41 s = count41 s ((s.regs.get .rcx).toNat % 64) := dynamic41Step s h.live
  rw [hb,hh,count41]
  split
  next hz =>
    rw [hz,BitVec.ushiftRight_zero]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
    · intro g hg _ _ _ _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · intro g hg
      cases g <;> first | rfl | exact (hg rfl).elim
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private def count63 (s : Cpu) (n : Nat) :=
  if n = 0 then (s.setReg .q .rax (s.regs.get .rax)).setRip (s.rip+3)
  else shifted s .shl .rax n (s.regs.get .rax <<< n) 3

private theorem dynamic63Step (s : Cpu) (h : s.ms = none) :
    step op63 s = count63 s ((s.regs.get .rcx).toNat % 64) := by
  let bits := (s.getReg .b .rcx).setWidth 8
  have eq : Flags.shiftCount .q bits = (s.regs.get .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have same : step op63 s = step ⟨.shift .shl .q (.reg .rax) (.imm8 bits),3⟩ s := by
    simp [op63, step, bits, h]
  rw [same,← eq,count63]
  split
  next hz =>
    rw [step_shift_reg_zero _ _ _ _ h hz]
    simp only [getReg_q,trunc_q,Value.writeView,BitVec.shiftLeft_zero]
    rfl
  next hn =>
    rw [step_shift_reg_nonzero _ _ _ _ h hn]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl

private theorem step63 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 63 mem) (hb : b = step op63 s) :
    At e b 66 mem ∧ b.regs.get .rax = s.regs.get .rax <<< ((s.regs.get .rcx).toNat % 64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step op63 s = count63 s ((s.regs.get .rcx).toNat % 64) := dynamic63Step s h.live
  rw [hb,hh,count63]
  split
  next hz =>
    rw [hz,BitVec.shiftLeft_zero]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
    · intro g hg _ _ _ _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · intro g hg
      cases g <;> first | rfl | exact (hg rfl).elim
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]


private def mergeAt (s : Cpu) := s.regs.get .rsi + s.regs.get .r11
private def mergedVal (s : Cpu) :=
  Value.trunc .b (s.mem.readSize .b (mergeAt s) ||| s.getReg .b .rax)

private theorem step66 {s : Cpu} (h : s.ms = none) :
    step op66 s = ({ (s.writeMem .b (mergeAt s) (mergedVal s)) with
      flags := Flags.logic .b (mergedVal s) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,
    mergedVal,mergeAt] <;> rfl

def loopPath (e : Env) : Nat → Log
  | 0 => (e.base+addr 13,op13) :: (e.base+addr 16,op16) :: (e.base+addr 76,op76) :: (e.base+addr 79,op79) :: exitPath e 82
  | n+1 => (e.base+addr 13,op13) :: (e.base+addr 16,op16) :: (e.base+addr 18,op18) :: (e.base+addr 21,op21) :: (e.base+addr 25,op25) :: (e.base+addr 34,op34) :: (e.base+addr 37,op37) :: (e.base+addr 41,op41) ::
    (e.base+addr 44,op44) :: (e.base+addr 48,op48) :: (e.base+addr 52,op52) :: (e.base+addr 55,op55) :: (e.base+addr 59,op59) :: (e.base+addr 63,op63) :: (e.base+addr 66,op66) :: (e.base+addr 70,op70) :: (e.base+addr 74,op74) :: loopPath e n

def loopData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => ⟨true,addr a.cursor,8⟩ :: returnData e
  | i,n+1 => ⟨false,addr (src a+i/8),1⟩ :: ⟨false,addr (target a i),1⟩ ::
    ⟨true,addr (target a i),1⟩ :: loopData e a (i+1) n

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) :: (e.base+addr 7,op7) :: (e.base+addr 10,op10) :: loopPath e a.size

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.aggregate+136),8⟩ :: ⟨false,addr a.cursor,8⟩ :: loopData e a 0 a.size

variable {e : Env} {m : Memory} {a : Args}

private structure Row (e : Env) (m : Memory) (a : Args) (i : Nat) (s : Cpu) (k : Nat) : Prop where
  live : At e s k s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  srcPtr : s.regs.get .rdi = addr a.aggregate
  dest : s.regs.get .rsi = addr a.bits
  ptr : s.regs.get .rdx = addr a.cursor
  size : s.regs.get .r8 = addr a.size
  pos : s.regs.get .r9 = addr a.pos
  ix : s.regs.get .r10 = addr i
  done : Progress m a s.mem.read i

private theorem storeByte {s t : Cpu} {x : BitVec 8} {pos i : Nat} {p : Val}
    (h : s.ms = none) (eq : t = step op66 s) (ptr : mergeAt s = p)
    (val : s.regs.get .rax = placedBit x pos i) :
    t.mem.read p = combine x (s.mem.read p) pos i ∧
    ∀ q, q ≠ p → t.mem.read q = s.mem.read q := by
  have bm : t.mem = s.mem.writeSize .b p (mergedVal s) := by rw [eq,step66 h,ptr];rfl
  constructor
  · rw [bm,← joined]
    simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,mergedVal,ptr,Cpu.getReg,Value.trunc,val,
      Mem.readSize,Mem.readN,Size.bytes,
      show Size.b.mask.setWidth 8 = BitVec.allOnes 8 from rfl,BitVec.or_comm]
    simp only [show ∀ z : BitVec 8, z &&& 255#8 = z by decide]
  · intro q ne;rw [bm];apply writeN_read_outside _ _ _ _ 1
    intro j hj;rw [show j = 0 by omega];simpa using ne
private theorem step59 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 59 mem) (hb : b = step op37 s) :
    At e b 63 mem ∧ b.regs.get .rcx = s.regs.get .rcx &&& 7 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step op37 s = ({ s.setReg .q .rcx (s.regs.get .rcx &&& 7) with
      flags := Flags.logic .q (s.regs.get .rcx &&& 7) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} }).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult,Ea.addr,Ea.offset] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem body (he : Entry m a) (ha : admitted e m a) {i : Nat} {s18 : Cpu}
    (h : Row e m a i s18 18) (hi : i < a.size) :
    ∃ t, Row e m a (i+1) t 13 ∧ ∀ l acc, Runs e m a t l acc → Runs e m a s18
      ((e.base+addr 18,op18) :: (e.base+addr 21,op21) :: (e.base+addr 25,op25) :: (e.base+addr 34,op34) :: (e.base+addr 37,op37) :: (e.base+addr 41,op41) ::
        (e.base+addr 44,op44) :: (e.base+addr 48,op48) :: (e.base+addr 52,op52) :: (e.base+addr 55,op55) :: (e.base+addr 59,op59) :: (e.base+addr 63,op63) :: (e.base+addr 66,op66) :: (e.base+addr 70,op70) :: (e.base+addr 74,op74) :: l)
      (⟨false,addr (src a+i/8),1⟩ :: ⟨false,addr (target a i),1⟩ ::
       ⟨true,addr (target a i),1⟩ :: acc) := by
  have H18 := h.live
  have code := h.code
  have := bounds he
  have ix : i < 2^64 := by omega
  have endIx : a.pos+i < 2^64 := by omega
  obtain ⟨s21,e18⟩ : ∃ t, t = step op18 s18 := ⟨_,rfl⟩
  obtain ⟨H21,v21,r21⟩ := step18 H18 e18
  obtain ⟨s25,e21⟩ : ∃ t, t = step op21 s21 := ⟨_,rfl⟩
  obtain ⟨H25,v25,r25⟩ := step21 H21 e21
  obtain ⟨s34,e25⟩ : ∃ t, t = step op25 s25 := ⟨_,rfl⟩
  obtain ⟨H34,v34,r34⟩ := step25 H25 e25
  obtain ⟨s37,e34⟩ : ∃ t, t = step op34 s34 := ⟨_,rfl⟩
  obtain ⟨H37,v37,r37⟩ := step34 H34 e34
  obtain ⟨s41,e37⟩ : ∃ t, t = step op37 s37 := ⟨_,rfl⟩
  obtain ⟨H41,v41,r41⟩ := step37 H37 e37
  obtain ⟨s44,e41⟩ : ∃ t, t = step op41 s41 := ⟨_,rfl⟩
  obtain ⟨H44,v44,r44⟩ := step41 H41 e41
  obtain ⟨s48,e44⟩ : ∃ t, t = step op44 s44 := ⟨_,rfl⟩
  obtain ⟨H48,v48,r48⟩ := step44 H44 e44
  obtain ⟨s52,e48⟩ : ∃ t, t = step op48 s48 := ⟨_,rfl⟩
  obtain ⟨H52,v52,r52⟩ := step48 H48 e48
  obtain ⟨s55,e52⟩ : ∃ t, t = step op52 s52 := ⟨_,rfl⟩
  obtain ⟨H55,v55,r55⟩ := step52 H52 e52
  obtain ⟨s59,e55⟩ : ∃ t, t = step op55 s55 := ⟨_,rfl⟩
  obtain ⟨H59,v59,r59⟩ := step55 H55 e55
  obtain ⟨s63,e59⟩ : ∃ t, t = step op59 s59 := ⟨_,rfl⟩
  obtain ⟨H63,v63,r63⟩ := step59 H59 e59
  obtain ⟨s66,e63⟩ : ∃ t, t = step op63 s63 := ⟨_,rfl⟩
  obtain ⟨H66,v66,r66⟩ := step63 H63 e63
  have srcLoc : s25.regs.get .rdi + s25.regs.get .rax + 152 = addr (src a+i/8) := by
    rw [v25,v21,r25 _ (by decide),r21 _ (by decide),h.srcPtr,h.ix,octetIndex ix]
    change addr a.aggregate + addr (i/8) + addr 152 = _
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,show a.aggregate+i/8+152 = src a+i/8 by unfold src;omega]
  have acc25 : accessOf op25 s25 = [⟨false,addr (src a+i/8),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op25,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    exact srcLoc
  have p : s52.regs.get .rcx = addr (a.pos+i) := by
    rw [v52,r48 _ (by decide),r44 _ (by decide),r41 _ (by decide),r37 _ (by decide),r34 _ (by decide),r25 _ (by decide),r21 _ (by decide),r48 _ (by decide),r44 _ (by decide),r41 _ (by decide),r37 _ (by decide),r34 _ (by decide),r25 _ (by decide),r21 _ (by decide),h.pos,h.ix,← BitVec.ofNat_add]
  have loc : s66.regs.get .rsi + s66.regs.get .r11 = addr (target a i) := by
    rw [r66 _ (by decide : GPR.r11 ≠ .rax),r63 _ (by decide),v59,v55,p,octetIndex endIx,
        r66 _ (by decide),r63 _ (by decide),r59 _ (by decide),r55 _ (by decide),r52 _ (by decide),r48 _ (by decide),r44 _ (by decide),r41 _ (by decide),r37 _ (by decide),r34 _ (by decide),r25 _ (by decide),r21 _ (by decide),h.dest,← BitVec.ofNat_add];rfl
  let x := s18.mem.read (addr (src a+i/8))
  have first : s41.regs.get .rcx = addr (i%8) := by
    rw [v41,v37,r34 _ (by decide),r25 _ (by decide),r21 _ (by decide),h.ix,bitIndex ix]
  have second : s63.regs.get .rcx = addr ((a.pos+i)%8) := by
    rw [v63,r59 _ (by decide),r55 _ (by decide),p,bitIndex endIx]
  have value : s66.regs.get .rax = placedBit x a.pos i := by
    rw [v66,r63 _ (by decide),r59 _ (by decide),r55 _ (by decide),r52 _ (by decide),
        v48,v44,r41 _ (by decide),r37 _ (by decide),v34,srcLoc,H25.memory,first,second,indexNat,indexNat]
    rfl
  have acc66 : accessOf op66 s66 =
      [⟨false,addr (target a i),1⟩,⟨true,addr (target a i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op66,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,loc]
  obtain ⟨s70,e66⟩ : ∃ t, t = step op66 s66 := ⟨_,rfl⟩
  have H70 : At e s70 70 s70.mem := by
    rw [e66,step66 H66.live]
    exact ⟨H66.live,by rw [Cpu.setRip_rip,H66.pc,BitVec.add_assoc];rfl,rfl,H66.regs,H66.direction,H66.fp⟩
  have r70 : s70.regs = s66.regs := by rw [e66,step66 H66.live];rfl
  obtain ⟨byte,outside⟩ := storeByte H66.live e66 (show mergeAt s66 = _ from loc) value
  rw [H66.memory] at byte outside
  have done : Progress m a s70.mem.read (i+1) := advance he h.done hi byte outside
  have hw : Writable a (addr (target a i)) := .inr (targetIn he hi)
  have img : bytesLoaded (imageBytes a.preset) e.base s70.mem := by
    refine ⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    rw [outside (e.base + addr j.val) (fun eq => ha.2.dataApart _ (by rw [eq];exact hw) inCode)]
    exact (code.2 j).2
  obtain ⟨s74,e70⟩ : ∃ t, t = step op70 s70 := ⟨_,rfl⟩
  obtain ⟨H74,v74,r74⟩ := step70 H70 e70
  obtain ⟨s76,e74⟩ : ∃ t, t = step op74 s74 := ⟨_,rfl⟩
  have dest : s74.rip + addr 2 + (-63) = e.base + addr 13 := by
    rw [H74.pc,BitVec.add_assoc,BitVec.add_assoc];apply congrArg (fun x => e.base+x);decide
  have canon : canonical (s74.rip + addr 2 + (-63)) = true := by
    rw [dest];exact (img.2 ⟨13,by rw [bodySize];unfold length;decide⟩).1
  have jump : s76 = {s74 with rip := e.base + addr 13} := by
    rw [e74,op74,step_jmp_rel _ _ _ H74.live canon]
    change {s74 with rip := s74.rip + addr 2 + (-63)} = _
    rw [dest]
  have H76 : At e s76 13 s70.mem := by
    rw [jump]; exact ⟨H74.live,rfl,H74.memory,H74.regs,H74.direction,H74.fp⟩
  have r76 : s76.regs = s74.regs := by rw [jump]
  have keep (g : GPR) (hg : g = .rdi ∨ g = .rsi ∨ g = .rdx ∨ g = .r8 ∨ g = .r9 ∨ g = .r10) :
      s66.regs.get g = s18.regs.get g := by
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [r66 _ (by decide),r63 _ (by decide),r59 _ (by decide),r55 _ (by decide),r52 _ (by decide),r48 _ (by decide),r44 _ (by decide),r41 _ (by decide),r37 _ (by decide),r34 _ (by decide),r25 _ (by decide),r21 _ (by decide)]
  refine ⟨s76,⟨H76.self,by rw [H76.memory];exact img,?_,?_,?_,?_,?_,?_,by rw [H76.memory];exact done⟩,?_⟩
  · rw [r76,r74 _ (by decide),r70,keep _ (by simp),h.srcPtr]
  · rw [r76,r74 _ (by decide),r70,keep _ (by simp),h.dest]
  · rw [r76,r74 _ (by decide),r70,keep _ (by simp),h.ptr]
  · rw [r76,r74 _ (by decide),r70,keep _ (by simp),h.size]
  · rw [r76,r74 _ (by decide),r70,keep _ (by simp),h.pos]
  · rw [r76,v74,r70,keep _ (by simp),h.ix]
    unfold addr;rw [BitVec.ofNat_add];rfl
  intro l acc r
  have z74 := prepend ha H74 (by rw [H74.memory];exact img) (enc74 _).1 (enc74 _).2 e74 rfl rfl rfl (items := []) rfl r
  have z70 := prepend ha H70 (by rw [H70.memory];exact img) (enc70 _).1 (enc70 _).2 e70 rfl rfl rfl (items := []) rfl z74
  have z66 := prepend ha H66 (by rw [H66.memory];exact code) (enc66 _).1 (enc66 _).2 e66 rfl rfl rfl acc66 z70
  have z63 := prepend ha H63 (by rw [H63.memory];exact code) (enc63 _).1 (enc63 _).2 e63 rfl rfl rfl (items := []) rfl z66
  have z59 := prepend ha H59 (by rw [H59.memory];exact code) (enc59 _).1 (enc59 _).2 e59 rfl rfl rfl (items := []) rfl z63
  have z55 := prepend ha H55 (by rw [H55.memory];exact code) (enc55 _).1 (enc55 _).2 e55 rfl rfl rfl (items := []) rfl z59
  have z52 := prepend ha H52 (by rw [H52.memory];exact code) (enc52 _).1 (enc52 _).2 e52 rfl rfl rfl (items := []) rfl z55
  have z48 := prepend ha H48 (by rw [H48.memory];exact code) (enc48 _).1 (enc48 _).2 e48 rfl rfl rfl (items := []) rfl z52
  have z44 := prepend ha H44 (by rw [H44.memory];exact code) (enc44 _).1 (enc44 _).2 e44 rfl rfl rfl (items := []) rfl z48
  have z41 := prepend ha H41 (by rw [H41.memory];exact code) (enc41 _).1 (enc41 _).2 e41 rfl rfl rfl (items := []) rfl z44
  have z37 := prepend ha H37 (by rw [H37.memory];exact code) (enc37 _).1 (enc37 _).2 e37 rfl rfl rfl (items := []) rfl z41
  have z34 := prepend ha H34 (by rw [H34.memory];exact code) (enc34 _).1 (enc34 _).2 e34 rfl rfl rfl (items := []) rfl z37
  have z25 := prepend ha H25 (by rw [H25.memory];exact code) (enc25 _).1 (enc25 _).2 e25 rfl rfl rfl acc25 z34
  have z21 := prepend ha H21 (by rw [H21.memory];exact code) (enc21 _).1 (enc21 _).2 e21 rfl rfl rfl (items := []) rfl z25
  have z18 := prepend ha H18 (by rw [H18.memory];exact code) (enc18 _).1 (enc18 _).2 e18 rfl rfl rfl (items := []) rfl z21
  exact z18

private theorem closeLoop (he : Entry m a) (ha : admitted e m a) {s76 : Cpu}
    (h : Row e m a a.size s76 76) :
    Runs e m a s76 ((e.base+addr 76,op76) :: (e.base+addr 79,op79) :: exitPath e 82) (⟨true,addr a.cursor,8⟩ :: returnData e) := by
  have H76 := h.live
  have code := h.code
  have := bounds he
  obtain ⟨s79,e76⟩ : ∃ t, t = step op76 s76 := ⟨_,rfl⟩
  obtain ⟨H79,v79,r79⟩ := step76 H76 e76
  have loc : s79.regs.get .rdx = addr a.cursor := by rw [r79 _ (by decide),h.ptr]
  have val : s79.regs.get .r9 = addr (total a) := by rw [v79,h.pos,h.size,← BitVec.ofNat_add];rfl
  obtain ⟨s82,e79⟩ : ∃ s, s = step op79 s79 := ⟨_,rfl⟩
  let buf := s76.mem.writeSize .q (addr a.cursor) (addr (total a))
  have H82 : At e s82 82 buf := by
    rw [e79,wordStep H79.live,loc,val]
    refine ⟨H79.live,by rw [Cpu.setRip_rip,H79.pc,BitVec.add_assoc];rfl,?_,H79.regs,H79.direction,H79.fp⟩
    change s79.mem.writeSize _ _ _ = _
    rw [H79.memory]
  have r82 : s82.regs = s79.regs := by rw [e79,wordStep H79.live];rfl
  have acc79 : accessOf op79 s79 = [⟨true,addr a.cursor,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op79,storeAt,Ea.addr,Ea.offset,loc]
  obtain ⟨img,w⟩ := writeWord ha code a.cursor (total a) he.cursorFit (by omega) (fun _ hp => .inl hp)
  have ok : Post m a 0 s82.mem.read := by
    rw [H82.memory]
    exact after he h.done w
  have run := finish he ha H82.self (by rw [H82.memory];exact img) (enc82 _) (enc84 _) ok
  have z79 := prepend ha H79 (by rw [H79.memory];exact code) (enc79 _).1 (enc79 _).2 e79 rfl rfl rfl acc79 run
  have z76 := prepend ha H76 (by rw [H76.memory];exact code) (enc76 _).1 (enc76 _).2 e76 rfl rfl rfl (items := []) rfl z79
  exact z76

private theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    {s13 : Cpu} (h : Row e m a i s13 13) (eq : i+n = a.size) :
    Runs e m a s13 (loopPath e n) (loopData e a i n) := by
  induction n generalizing i s13 <;> (
    have H13 := h.live
    have code := h.code
    have := bounds he
    obtain ⟨s16,e13⟩ : ∃ t, t = step op13 s13 := ⟨_,rfl⟩
    obtain ⟨H16,r16,above,flag⟩ := op13Write H13 e13 (by omega) (by omega) h.ix h.size
    obtain ⟨s18,e16⟩ : ∃ t, t = step op16 s16 := ⟨_,rfl⟩
    obtain ⟨H18,r18⟩ := jump (j := 76) H16.self (by rw [H16.memory];exact code) .ae 58 e16 _ flag
      (by decide) (by unfold length;decide)
    rw [H16.memory] at H18
    have row : Row e m a i s18 (if a.size ≤ i then 76 else 18) := by
      refine ⟨H18.self,by rw [H18.memory];exact code,?_,?_,?_,?_,?_,?_,by rw [H18.memory];exact h.done⟩
      all_goals rw [r18,r16]
      all_goals first | exact h.srcPtr | exact h.dest | exact h.ptr | exact h.size | exact h.pos | exact h.ix
    have pre (l acc) (r : Runs e m a s18 l acc) : Runs e m a s13 ((e.base+addr 13,op13) :: (e.base+addr 16,op16) :: l) acc := by
      have z16 := prepend ha H16 (by rw [H16.memory];exact code) (enc16 _).1 (enc16 _).2 e16 rfl rfl rfl (items := []) rfl r
      have z13 := prepend ha H13 (by rw [H13.memory];exact code) (enc13 _).1 (enc13 _).2 e13 rfl rfl rfl (items := []) rfl z16
      exact z13
    rw [loopPath,loopData]
    apply pre
    first
    | (simp only [Nat.add_zero] at eq
       subst i
       rw [ite_eq_left (by omega)] at row
       exact closeLoop he ha row)
    | (have hi : i < a.size := by omega
       rw [ite_eq_right (by omega)] at row
       obtain ⟨t,ht,prefixRun⟩ := body he ha row hi
       rename_i n ih
       exact prefixRun _ _ (ih (i+1) ht (by omega))))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory


  have agg : e.cpu.regs.get .rdi = addr a.aggregate := ha.2.argValues 0 (by simp [argsList])
  have bits : e.cpu.regs.get .rsi = addr a.bits := ha.2.argValues 1 (by simp [argsList])
  have ptr : e.cpu.regs.get .rdx = addr a.cursor := ha.2.argValues 2 (by simp [argsList])
  have := bounds he
  obtain ⟨s7,e0⟩ : ∃ t, t = step op0 e.cpu := ⟨_,rfl⟩
  have ptr0 : e.cpu.regs.get .rdi + addr 136 = addr (a.aggregate+136) := by rw [agg,← BitVec.ofNat_add]
  obtain ⟨H7,v7,r7⟩ := read0 H0 e0 (a.aggregate+136) a.size ptr0 (by unfold Fits;omega) (by rw [mem,he.sizeEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr (a.aggregate+136),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,ptr0]
  have ptr7 : s7.regs.get .rdx = addr a.cursor := by rw [r7 _ (by decide),ptr]
  have acc7 : accessOf op7 s7 = [⟨false,addr a.cursor,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op7,readAt,Ea.addr,Ea.offset,ptr7]
  obtain ⟨s10,e7⟩ : ∃ t, t = step op7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,v10,r10⟩ := read7 H7 e7 a.cursor a.pos (by rw [ptr7];exact BitVec.add_zero _) he.cursorFit (by rw [mem,he.posEq])
  obtain ⟨s13,e10⟩ : ∃ t, t = step op10 s10 := ⟨_,rfl⟩
  obtain ⟨H13,v13,r13⟩ := step10 H10 e10
  have row : Row e m a 0 s13 13 := by
    refine ⟨H13.self,by rw [H13.memory];exact code,?_,?_,?_,?_,?_,v13,?_⟩
    · rw [r13 _ (by decide),r10 _ (by decide),r7 _ (by decide),agg]
    · rw [r13 _ (by decide),r10 _ (by decide),r7 _ (by decide),bits]
    · rw [r13 _ (by decide),r10 _ (by decide),ptr7]
    · rw [r13 _ (by decide),r10 _ (by decide),v7]
    · rw [r13 _ (by decide),v10]
    · rw [H13.memory,mem];exact start
  have tail := loop he ha a.size 0 row (Nat.zero_add _)
  have z10 := prepend ha H10 (by rw [H10.memory];exact code) (enc10 _).1 (enc10 _).2 e10 rfl rfl rfl (items := []) rfl tail
  have z7 := prepend ha H7 (by rw [H7.memory];exact code) (enc7 _).1 (enc7 _).2 e7 rfl rfl rfl acc7 z10
  have z0 := prepend ha H0 (by rw [H0.memory];exact code) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 z7
  exact z0
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

private theorem loopAllowed (e : Env) (he : Entry m a) (i n : Nat)
    (eq : i+n = a.size) : ∀ x ∈ loopData e a i n, Allowed e a x := by
  induction n generalizing i with
  | zero =>
    intro x hx
    rw [loopData,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact .inr (fun _ hj => .inl (cwWithin he.cursorFit (by decide : 0+8 ≤ 8) hj))
    · exact .inl (List.mem_singleton.mp hx)
  | succ n ih =>
    intro x hx
    simp only [loopData,List.mem_cons] at hx
    have hi : i < a.size := by omega
    rcases hx with rfl|rfl|rfl|hx
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact .inl (sourceIn he hi)
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact .inr (.inl (targetIn he hi))
    · right
      intro k hk
      change k < 1 at hk
      rw [show k = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
      exact .inr (targetIn he hi)
    · exact ih (i+1) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact .inr (fun _ hj => .inl (cwWithin he.aggFit (by decide : 136+8 ≤ 504) hj))
  · exact .inr (fun _ hj => .inr (.inr (cwWithin he.cursorFit (by decide : 0+8 ≤ 8) hj)))
  · exact loopAllowed e he 0 a.size (Nat.zero_add _) x hx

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



private theorem pathSize (e : Env) (n : Nat) : (loopPath e n).length = 6 + 17*n := by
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
    simp only [pathSize,List.length_cons];omega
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
  have data (z j : Nat) : loopData e₁ a z j = loopData e₂ a z j := by
    induction j generalizing z with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,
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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceCopyBits.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x30000, 0x20038, 0x40000, 0, 0⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.aggregate)).set .rsi (addr args.bits)).set .rdx (addr args.cursor)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have sp0 : span args = 0 := by decide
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
        rw [bodySize,show length .minimal = 85 from rfl]; bv_omega

      · change ¬(Within 0x30000 504 p ∨ Within 0x20038 (span args) p ∨ Within 0x40000 8 p)
        rw [sp0]
        unfold Within
        omega
      · change ¬(Within 0x40000 8 p ∨ Within 0x20038 (span args) p)
        rw [sp0]
        unfold Within
        omega
    · intro p hp
      change Within 0x40000 8 p ∨ Within 0x20038 (span args) p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [sp0] at hp
      unfold Within at hp
      rw [bodySize,show length .minimal = 85 from rfl];bv_omega

end Lantern.X86_64.ProduceCopyBits
