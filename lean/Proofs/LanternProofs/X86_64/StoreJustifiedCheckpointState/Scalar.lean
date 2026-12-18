import LanternProofs.X86_64.StoreJustifiedCheckpointState.Leave
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

theorem i7Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+7) mem ∧
    b.regs.get .r13 = (s.mem.readSize .q (s.regs.get .rdi + 288)) ∧
    ∀ g, g ≠ .r13 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i8Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+7) mem ∧
    b.regs.get .r12 = (s.mem.readSize .q (s.regs.get .rdi + 280)) ∧
    ∀ g, g ≠ .r12 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i9Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i9 s) :
    At e b (i+3) mem ∧
    b.regs.get .r12 = (s.regs.get .r12) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r12 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i10Write (p : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+7) mem ∧
    b.regs.get .r15 = (s.mem.readSize .q (s.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset p+8))) ∧
    ∀ g, g ≠ .r15 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i11Write (p : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i11 p) s) :
    At e b (i+7) mem ∧
    b.regs.get .r14 = (s.mem.readSize .q (s.regs.get .rsi + addr (GetTotalActiveBalance.validatorsOffset p))) ∧
    ∀ g, g ≠ .r14 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i12Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+3) mem ∧
    b.regs.get .r14 = (s.regs.get .r14) + (s.regs.get .rsi) ∧
    ∀ g, g ≠ .r14 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i13Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r15) (s.regs.get .r13) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump14 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 51 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i14 s)
    (taken : Bool) (flag : Cc.eval .a s.flags = taken) :
    At e t (if taken then 316 else 57) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 57 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (259) = e.base + addr 316 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (259)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨316,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 316 else e.base+addr 57} := by
    rw [ht,i14,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i15Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsi + 48)) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i16Write (p : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i16 p) s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) >>> (if p = .mainnet then 5 else 3 : Nat) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [hb,i16,step_shift_reg_nonzero .shr .q .rcx _ (show Live s from h.live) (by cases p <;> decide)]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · cases p <;> simp [Value.writeView,trunc_q,getReg_q,Regs.get_set_same,show Flags.shiftCount .q (amount .mainnet) = 5 from rfl,show Flags.shiftCount .q (amount .minimal) = 3 from rfl]
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i17Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i18Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+2) mem ∧
    b.regs.get .rdx = 0 ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i19Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = (s.regs.get .r14) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i20Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdx) (s.regs.get .r15) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump21 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 75 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i21 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 133 else 77) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 77 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (56) = e.base + addr 133 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (56)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨133,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 133 else e.base+addr 77} := by
    rw [ht,i21,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i22Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = 0 ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i23Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + 104)) (s.regs.get .rcx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump24 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 84 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i24 s)
    (taken : Bool) (flag : Cc.eval .a s.flags = taken) :
    At e t (if taken then 106 else 86) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 86 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 106 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨106,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 106 else e.base+addr 86} := by
    rw [ht,i24,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i25Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + 112)) (s.regs.get .rcx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump26 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 90 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i26 s)
    (taken : Bool) (flag : Cc.eval .be s.flags = taken) :
    At e t (if taken then 106 else 92) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 92 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 106 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨106,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 106 else e.base+addr 92} := by
    rw [ht,i26,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i27Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+5) mem ∧
    b.flags = Flags.sub .b (s.mem.readSize .b (s.regs.get .r8 + 88)) (0 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump28 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 97 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i28 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 106 else 99) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 99 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (7) = e.base + addr 106 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨106,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 106 else e.base+addr 99} := by
    rw [ht,i28,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i29Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (1 : Val) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i30Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .r9) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump31 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 109 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i31 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 121 else 111) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 111 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (10) = e.base + addr 121 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨121,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 121 else e.base+addr 111} := by
    rw [ht,i31,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i32Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + 80)) s.flags ∧
    b.regs.get .rax = (s.regs.get .rax) + (s.mem.readSize .q (s.regs.get .r8 + 80)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump33 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 115 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i33 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 296 else 121) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 121 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (175) = e.base + addr 296 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (175)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨296,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 296 else e.base+addr 121} := by
    rw [ht,i33,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i34Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+7) mem ∧
    b.regs.get .r8 = (s.regs.get .r8) + (128 : Val) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i35Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i35 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdx = (s.regs.get .rdx) + 1 ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump36 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 131 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i36 s) :
    At e t 72 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-61) = e.base + addr 72 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-61)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨72,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i36,step_jmp_rel (-61) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i37Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (1000000000 : Val) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i38Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem i39Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (if Cc.eval .b s.flags then (s.regs.get .r9) else (s.regs.get .rax)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  split <;> rename_i ht
  all_goals refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  all_goals intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i40Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+7) (s.mem.writeSize .q (s.regs.get .rdi + 256) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i41Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+2) mem ∧
    b.regs.get .rdx = 0 ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i42Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdx) (s.regs.get .r13) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump43 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 159 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i43 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 242 else 161) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 161 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (81) = e.base + addr 242 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (81)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨242,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 242 else e.base+addr 161} := by
    rw [ht,i43,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i44Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+5) mem ∧
    b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .r12 + 24)) ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i45Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+3) mem ∧
    b.regs.get .rsi = (s.regs.get .rsi) &&& 26 ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i46Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i47Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdx) (s.regs.get .r15) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump48 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 174 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i48 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 223 else 176) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 176 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (47) = e.base + addr 223 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (47)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨223,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 223 else e.base+addr 176} := by
    rw [ht,i48,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i49Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = 0 ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i50Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .r14 + 104)) (s.regs.get .rcx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump51 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 183 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i51 s)
    (taken : Bool) (flag : Cc.eval .a s.flags = taken) :
    At e t (if taken then 205 else 185) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 185 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 205 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨205,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 205 else e.base+addr 185} := by
    rw [ht,i51,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i52Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .r14 + 112)) (s.regs.get .rcx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump53 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 189 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i53 s)
    (taken : Bool) (flag : Cc.eval .be s.flags = taken) :
    At e t (if taken then 205 else 191) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 191 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 205 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨205,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 205 else e.base+addr 191} := by
    rw [ht,i53,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i54Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+5) mem ∧
    b.flags = Flags.sub .b (s.mem.readSize .b (s.regs.get .r14 + 88)) (0 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump55 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 196 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i55 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 205 else 198) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 198 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (7) = e.base + addr 205 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨205,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 205 else e.base+addr 198} := by
    rw [ht,i55,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i56Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (1 : Val) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i57Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) mem ∧
    b.regs.get .rsi = (s.regs.get .rsi) ||| (4 : Val) ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i58Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+3) mem ∧
    b.regs.get .rsi = (s.regs.get .rsi) ||| (s.regs.get .r9) ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i59Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r14 + 80)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i60Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+7) mem ∧
    b.regs.get .r14 = (s.regs.get .r14) + (128 : Val) ∧
    ∀ g, g ≠ .r14 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i61Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+5) (s.mem.writeSize .q (s.regs.get .r12 + 16) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i62Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i62 s) :
    At e b (i+5) (s.mem.writeSize .q (s.regs.get .r12 + 24) (s.regs.get .rsi)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i63Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧
    b.regs.get .r12 = (s.regs.get .r12) + (32 : Val) ∧
    ∀ g, g ≠ .r12 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i64Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdx = (s.regs.get .rdx) + 1 ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump65 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 240 mem) (M : Frame (frameMemory e).read a mem.read) (ht : t = step i65 s) :
    At e t 156 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-86) = e.base + addr 156 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-86)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨156,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i65,step_jmp_rel (-86) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i66Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+7) mem ∧
    b.regs.get .rax = (s.regs.get .rdi + 216) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i67Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rdi + 24) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i72Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+4) mem ∧
    b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rcx + 32)) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i73Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rax + 32) (s.regs.get .r11)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i74Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i83Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (4 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i92Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i92 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (1 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim


end Lantern.X86_64.StoreJustifiedCheckpointState
