import LanternProofs.X86_64.UpgradeSize.Stack
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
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

theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]


theorem addressWrite (d : Val) {mem : Mem} (h : At e s i mem) (hb : b = step (i0 d) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = s.rip + 7 + d ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [hb,i0,step_lea .q .rcx _ (show Live s from h.live) rfl]
  simp [Ea.offset,Value.writeView,trunc_q]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem i1Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i1 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rcx)) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i2Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i2 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) + (8 : Val) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i3Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i4Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩


theorem i6Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i6 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) + (s.regs.get .rdi) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i7Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rax + (8))) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i8Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+4) mem ∧
    b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rcx + (8))) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i11Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧
    b.regs.get .r9 = (s.regs.get .r10) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i12Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) * (s.regs.get .r11) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i24Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i24 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx + (16))) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i25Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .rax) + (s.regs.get .rsi) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i26Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧
    b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rax)) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i27Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+4) mem ∧
    b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rcx + (40))) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i28Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r11) (s.regs.get .r10) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩


theorem i30Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+4) mem ∧
    b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rcx + (24))) ∧
    ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i31Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i31 s) :
    At e b (i+4) mem ∧
    b.regs.get .r10 = (s.regs.get .r10) * (s.regs.get .r11) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i32Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.add .q (s.regs.get .r9) (s.regs.get .r10) s.flags ∧
    b.regs.get .r9 = (s.regs.get .r9) + (s.regs.get .r10) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim


theorem i34Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rcx + (32))) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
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
    b.flags = Flags.sub .q (s.regs.get .r9) (s.regs.get .rax) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem i36Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (if Cc.eval .b s.flags then (s.regs.get .rax) else (s.regs.get .r9)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  split <;> rename_i ht
  all_goals refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  all_goals intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem i37Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.add .q (s.regs.get .r9) (7 : Val) s.flags ∧
    b.regs.get .r9 = (s.regs.get .r9) + (7 : Val) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim


theorem i39Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) >>> (3 : Nat) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    show Flags.shiftCount .q 3#8 = 3 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i40Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .r9) <<< (3 : Nat) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    show Flags.shiftCount .q 3#8 = 3 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i41Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.add .q (s.regs.get .r8) (s.regs.get .r9) s.flags ∧
    b.regs.get .r8 = (s.regs.get .r8) + (s.regs.get .r9) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim


theorem i43Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) + (48 : Val) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim


theorem i45Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+3) (s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r8)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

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
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i48Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (4 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim
theorem jump5 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 20 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i5 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 124 else 22) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 22 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (102) = e.base + addr 124 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (102)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨124,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 124 else e.base+addr 22} := by
    rw [ht,i5,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump29 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 57 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i29 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 63) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 63 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (190) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (190)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 63} := by
    rw [ht,i29,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump33 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 74 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i33 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 80) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 80 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (173) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (173)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 80} := by
    rw [ht,i33,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump38 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 95 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i38 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 101) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 101 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (152) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (152)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 101} := by
    rw [ht,i38,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump42 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 112 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i42 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 118) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 118 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (135) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (135)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 118} := by
    rw [ht,i42,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump44 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 122 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i44 s) :
    At e t 14 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-110) = e.base + addr 14 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-110)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨14,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i44,step_jmp_rel (-110) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem jump134 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 131 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i134 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 247 else 133) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 133 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (114) = e.base + addr 247 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (114)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨247,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 247 else e.base+addr 133} := by
    rw [ht,i134,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump141 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 153 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i141 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 217 else 155) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 155 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (62) = e.base + addr 217 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (62)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨217,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 217 else e.base+addr 155} := by
    rw [ht,i141,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump147 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 171 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i147 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 247 else 173) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 173 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (74) = e.base + addr 247 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (74)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨247,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 247 else e.base+addr 173} := by
    rw [ht,i147,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump149 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 178 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i149 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 191 else 180) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 180 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (11) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (11)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨191,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 191 else e.base+addr 180} := by
    rw [ht,i149,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump151 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 184 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i151 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 200 else 186) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 186 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 200 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨200,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 200 else e.base+addr 186} := by
    rw [ht,i151,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump153 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 189 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i153 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 200 else 191) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 191 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 200 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨200,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 200 else e.base+addr 191} := by
    rw [ht,i153,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump155 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 198 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i155 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 200) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 200 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (53) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (53)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 200} := by
    rw [ht,i155,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump159 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 215 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i159 s) :
    At e t 168 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-49) = e.base + addr 168 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-49)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨168,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i159,step_jmp_rel (-49) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem jump161 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 220 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i161 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 247 else 222) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 222 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (25) = e.base + addr 247 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (25)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨247,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 247 else e.base+addr 222} := by
    rw [ht,i161,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump163 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 226 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i163 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 234 else 228) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 228 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 234 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨234,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 234 else e.base+addr 228} := by
    rw [ht,i163,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump165 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 232 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i165 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 253 else 234) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 234 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (19) = e.base + addr 253 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (19)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨253,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 253 else e.base+addr 234} := by
    rw [ht,i165,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem jump168 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 245 mem) (M : Guard e.cpu.mem.read a mem.read) (ht : t = step i168 s) :
    At e t 217 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-30) = e.base + addr 217 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-30)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨217,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i168,step_jmp_rel (-30) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp




end Lantern.X86_64.UpgradeSize
