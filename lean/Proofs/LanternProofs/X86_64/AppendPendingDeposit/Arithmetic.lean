import LanternProofs.X86_64.AppendPendingDeposit.Copy

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000


theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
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


variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat} {mem : Mem}

theorem At.same (h : At e s i mem) (len : Nat) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem)
    (saved : ∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (df : t.flags.df = s.flags.df)
    (fp : floatingState t = floatingState s) : At e t (i+len) mem :=
  ⟨live, by rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add],memory.trans h.memory,
    fun g hg => (saved g hg).trans (h.saved g hg),sp.trans h.sp,df.trans h.direction,fp.trans h.fp⟩

theorem jump (ha : admitted e m a) (h : At e s i e.cpu.mem) (cc : Cc) (disp off : Nat)
    (bound : off < bodyLen (shape a)) (atOff : i+2+disp = off)
    (ht : t = step ⟨.jcc cc (addr disp),2⟩ s) :
    At e t (if cc.eval s.flags then off else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + addr disp = e.base + addr off := by
    rw [fall,BitVec.add_assoc,← BitVec.ofNat_add,atOff]
  have canon : canonical (s.rip + addr 2 + addr disp) = true := by
    have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    rw [dest]
    exact (bytes.2 ⟨off,by rw [bodySize];exact bound⟩).1
  rw [ht,step_jcc cc _ h.live (fun _ => canon)]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.saved,h.sp,h.direction,h.fp⟩,rfl⟩
  split <;> rfl

theorem scaled (h : At e s i mem) (ht : t = step scale s) :
    At e t (i+7) mem ∧ t.regs.get .r8 = (Value.imulPair .q (s.regs.get .rcx) 192).1 ∧
    (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) := by
  have hh := step_imulr .q .r8 (.reg .rcx) (some 192)
    (s := s) (len := 7) (by simp [Live,h.live]) (by decide) rfl
  rw [ht,scale,hh]
  refine ⟨h.same 7 h.live rfl rfl ?_ rfl ?_ rfl,?_,?_⟩
  · intro g hg
    simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand,getReg_q,Value.writeView_q]
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem readStep (h : s.ms = none) (rd : GPR) (d : Nat) :
    step (load rd d) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get .rdi + addr d))).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,load,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,getReg_q]

theorem publishStep (h : s.ms = none) (k : Shape) :
    step (publish k) s =
      (s.writeMem .q (s.regs.get .rdi + addr (k.offset+8)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,getReg_q]

theorem flagB (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,uval_q]

theorem flagAE (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,uval_q]
  by_cases lt : a.toNat < b.toNat <;> simp [lt,Nat.le_of_not_lt,Nat.not_le_of_lt] <;> omega

theorem checkLimitStep (h : s.ms = none) :
    step checkLimit s = (s.setFlags (Flags.sub .q (s.regs.get .rcx) (134217728) s.flags)).setRip (s.rip+7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,checkLimit,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem cursorStep (h : s.ms = none) :
    step cursor s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r8)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cursor,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem capacityLeftStep (h : s.ms = none) :
    step capacityLeft s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,capacityLeft,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem checkRoomStep (h : s.ms = none) :
    step checkRoom s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (192) s.flags)).setRip (s.rip+7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,checkRoom,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem incStep (h : s.ms = none) :
    step inc s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip+4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,inc,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem targetStep (h : s.ms = none) :
    step target s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,target,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem lengthStep (h : s.ms = none) :
    step length s = (s.setReg .d .rcx 192).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,length,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl

theorem failStatusStep (h : s.ms = none) :
    step failStatus s = (s.setReg .d .rax 1).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,failStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult,Flags.subResult] <;> rfl


end Lantern.X86_64.AppendPendingDeposit
