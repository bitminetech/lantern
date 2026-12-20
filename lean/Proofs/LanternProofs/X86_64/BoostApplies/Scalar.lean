import LanternProofs.X86_64.BoostApplies.Stack
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem i0Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧
    b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdx + 8)) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i4Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + 280)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i11Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i14Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+7) mem ∧
    b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + 288)) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i21Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump24 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 24 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i24 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 69 else 26) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 26 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (43) = e.base + addr 69 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (43)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨69,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 69 else e.base+addr 26} := by
    rw [ht,i24,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i26Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + 24)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i30Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rax) &&& (22 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i34Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (18 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump38 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 38 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i38 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 179 else 44) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 44 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (135) = e.base + addr 179 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (135)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨179,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 179 else e.base+addr 44} := by
    rw [ht,i38,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i44Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (22 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump48 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 48 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i48 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 59 else 50) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 50 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 59 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨59,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 59 else e.base+addr 50} := by
    rw [ht,i48,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i50Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+4) mem ∧
    b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .r9 + 16)) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i54Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = (s.regs.get .r8) + (s.regs.get .r11) ∧
    b.flags = Flags.add .q (s.regs.get .r8) (s.regs.get .r11) s.flags ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump57 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 57 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i57 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 173 else 59) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 59 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (114) = e.base + addr 173 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (114)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨173,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 173 else e.base+addr 59} := by
    rw [ht,i57,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i59Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) + (32 : Val) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i63Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) - (1 : Val) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump67 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 67 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i67 s) :
    At e t 21 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-48) = e.base + addr 21 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-48)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨21,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i67,step_jmp_rel (-48) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i69Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdx)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i72Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump75 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 75 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i75 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 156 else 77) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 77 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (79) = e.base + addr 156 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (79)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨156,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 156 else e.base+addr 77} := by
    rw [ht,i75,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i77Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + 64)) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i81Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i81 s) :
    At e b (i+4) mem ∧
    b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + 72)) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i85Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + 264)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i92Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i92 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i95Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i95 s) :
    At e b (i+7) mem ∧
    b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + 272)) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i102Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump105 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 105 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i105 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 156 else 107) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 107 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (49) = e.base + addr 156 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (49)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨156,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 156 else e.base+addr 107} := by
    rw [ht,i105,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i107Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i107 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i107,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump110 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 110 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i110 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 143 else 112) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 112 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (31) = e.base + addr 143 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (31)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨143,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 143 else e.base+addr 112} := by
    rw [ht,i110,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i112Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i112 s) :
    At e b (i+7) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + 168)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i112,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i119Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i119 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rax) &&& (2 : Val) ∧
    b.flags = Flags.logic .q ((s.regs.get .rax) &&& (2 : Val)) s.undefBit.1 s.flags ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i119,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump123 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 123 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i123 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 143 else 125) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 125 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (18) = e.base + addr 143 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (18)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨143,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 143 else e.base+addr 125} := by
    rw [ht,i123,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i125Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + 72)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i129Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i129 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump132 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 132 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i132 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 143 else 134) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 134 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 143 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨143,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 143 else e.base+addr 134} := by
    rw [ht,i132,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i134Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i134 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + 64)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i134,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i138Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i138 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .rdx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i138,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem jump141 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 141 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i141 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 167 else 143) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 143 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (24) = e.base + addr 167 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (24)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨167,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 167 else e.base+addr 143} := by
    rw [ht,i141,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i143Write (pr : Preset) {mem : Mem}
    (h : At e s i mem) (hb : b = step (i143 pr) s) :
    At e b (i+7) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) + (addr (stride pr)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  cases pr <;> (
  simp [X86.step,i143,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem i150Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i150 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) - (1 : Val) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i150,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump154 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 154 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i154 s) :
    At e t 102 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-54) = e.base + addr 102 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-54)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨102,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i154,step_jmp_rel (-54) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i156Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i156 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (1 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i156,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem i161Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i161 s) :
    At e b (i+3) (s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i164Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i164 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i164,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i167Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i169Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i169 s) :
    At e b (i+3) (s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i169,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i173Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i173 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (4 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i173,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem i179Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i179 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (31 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i179,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.BoostApplies
