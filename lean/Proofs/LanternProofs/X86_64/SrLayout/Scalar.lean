import LanternProofs.X86_64.SrLayout.Leave
namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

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

theorem i7Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧
    b.regs.get .rbx = (s.mem.readSize .q (s.regs.get .rdi)) ∧
    ∀ g, g ≠ .rbx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i8Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧
    b.regs.get .rbp = (s.regs.get .rcx) ∧
    ∀ g, g ≠ .rbp → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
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
    b.regs.get .r15 = (s.regs.get .rdx) ∧
    ∀ g, g ≠ .r15 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i10Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+3) mem ∧
    b.regs.get .r13 = (s.mem.readSize .q (s.regs.get .rsi)) ∧
    ∀ g, g ≠ .r13 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i11Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+4) mem ∧
    b.regs.get .r14 = (s.regs.get .rsi + s.regs.get .r13) ∧
    ∀ g, g ≠ .r14 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i12Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+4) mem ∧
    b.regs.get .r12 = (s.regs.get .rsi + (24)) ∧
    ∀ g, g ≠ .r12 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem offsetWrite (disp : Val) {mem : Mem}
    (h : At e s i mem) (hb : b = step ⟨.lea .q .r9 {base := some .rcx, disp := disp},4⟩ s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .rcx + disp) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [hb,step_lea .q .r9 _ (show Live s from h.live) rfl]
  simp [Ea.offset,Value.writeView,trunc_q]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i13Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+4) mem ∧
    b.regs.get .r9 = (s.regs.get .rcx + (-24)) ∧
    ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  exact offsetWrite (-24) h hb

theorem i14Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r12 + (16))) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i15Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .rdi) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump16 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 46 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i16 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 63 else 48) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 48 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 63 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨63,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 63 else e.base+addr 48} := by
    rw [ht,i16,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i17Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r12)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i18Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdi = (s.regs.get .rdi) + (s.regs.get .rbx) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i19Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+5) mem ∧
    b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .r12 + (8))) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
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
    b.regs.get .rdi = (s.regs.get .rdi) >>> ((s.regs.get .rcx).toNat % 64) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  have eq : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = (s.regs.get .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg,Value.trunc,BitVec.toNat_setWidth,BitVec.toNat_and,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hb]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    eq,trunc_q,Flags.addResult,Flags.subResult]
  split
  all_goals refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,?_⟩
  all_goals intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i21Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+5) mem ∧
    b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .r12 + (32))) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i22Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i23Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rdi) (s.regs.get .rcx) s.flags ∧
    b.regs.get .rdi = (s.regs.get .rdi) - (s.regs.get .rcx) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  all_goals intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i24Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i24 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (if Cc.eval .b s.flags then (s.regs.get .rax) else (s.regs.get .rdi)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  split <;> rename_i ht
  all_goals refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  all_goals intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i25Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+5) mem ∧
    b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .r12 + (40))) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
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
    b.flags = Flags.sub .q (s.regs.get .rdi) (s.regs.get .rcx) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem i27Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (if Cc.eval .a s.flags then (s.regs.get .rcx) else (s.regs.get .rdi)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  split <;> rename_i ht
  all_goals refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  all_goals intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i28Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+5) mem ∧
    b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .r12 + (24))) ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i29Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .rdi) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i30Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+2) mem ∧
    b.regs.get .rdx = 0 ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i31Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i31 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = 0 ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i32Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdx = (s.regs.get .rdx) + (s.regs.get .rcx) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i33Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rcx + (63)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i34Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rax) >>> (6 : Nat) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    show Flags.shiftCount .q 6#8 = 6 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i35Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i35 s) :
    At e b (i+3) mem ∧
    b.regs.get .r8 = (s.regs.get .r8) + (s.regs.get .rax) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i36Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧
    b.flags = Flags.sub .q (s.regs.get .rcx) (1 : Val) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump37 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 120 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i37 s)
    (taken : Bool) (flag : Cc.eval .be s.flags = taken) :
    At e t (if taken then 131 else 122) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 122 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 131 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨131,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 131 else e.base+addr 122} := by
    rw [ht,i37,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i38Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) + (1 : Val) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i39Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .rcx) >>> (1 : Nat) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    show Flags.shiftCount .q 1#8 = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump40 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 129 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i40 s) :
    At e t 102 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-29) = e.base + addr 102 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-29)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨102,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i40,step_jmp_rel (-29) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i41Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+3) mem ∧
    b.regs.get .rcx = (s.regs.get .r13) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i42Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdx = (s.regs.get .rdx) <<< (5 : Nat) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    show Flags.shiftCount .q 5#8 = 5 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i43Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdx = (s.regs.get .rdx) + (s.regs.get .r13) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i44Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+4) mem ∧
    b.regs.get .r13 = (s.regs.get .rdx + s.regs.get .r8 * 8) ∧
    ∀ g, g ≠ .r13 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i45Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i46Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .rsi) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump47 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 150 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i47 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 165 else 152) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 152 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 165 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨165,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 165 else e.base+addr 152} := by
    rw [ht,i47,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i48Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.regs.get .r13) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i49Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+3) mem ∧
    b.regs.get .r10 = (s.regs.get .rdi) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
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
    b.regs.get .r10 = (s.regs.get .r10) * (s.regs.get .rsi) ∧
    ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    imulrEncodable,mulExact,trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i51Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧
    b.regs.get .r13 = (s.regs.get .r13) + (s.regs.get .r10) ∧
    ∀ g, g ≠ .r13 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i52Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .rbp) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump53 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 168 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i53 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 228 else 170) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 170 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (58) = e.base + addr 228 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (58)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨228,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 228 else e.base+addr 170} := by
    rw [ht,i53,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i54Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rbp) (s.regs.get .rdi)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i55Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+8) (s.mem.writeSize .q (s.regs.get .rbp + (8)) (0 : Val)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 8 = e.base + addr (i+8) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i56Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rbp + (16)) (s.regs.get .rcx)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i57Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rbp + (24)) (s.regs.get .rdx)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i58Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rbp + (32)) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i59Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rbp + (40)) (s.regs.get .rsi)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i60Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧
    b.regs.get .rbp = (s.regs.get .rbp) + (48 : Val) ∧
    ∀ g, g ≠ .rbp → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i61Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .r9 + s.regs.get .rdx) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i62Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i62 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.logic .q (s.regs.get .r8) s.undefBit.1 s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump63 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 209 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i63 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 228 else 211) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 211 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (17) = e.base + addr 228 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (17)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨228,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 228 else e.base+addr 211} := by
    rw [ht,i63,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i64Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+7) (s.mem.writeSize .q (s.regs.get .rax) (0 : Val)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 7 = e.base + addr (i+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i65Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i65 s) :
    At e b (i+4) mem ∧
    b.regs.get .rax = (s.regs.get .rax) + (8 : Val) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i65,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i66Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+4) mem ∧
    b.regs.get .r8 = (s.regs.get .r8) - (1 : Val) ∧
    ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem jump67 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} (ha : admitted e m a) (h : At e s 226 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i67 s) :
    At e t 206 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-22) = e.base + addr 206 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-22)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨206,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i67,step_jmp_rel (-22) live canon]
  refine ⟨⟨jump,h.sp,h.live,h.memory,?_,h.df⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



theorem i68Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+4) mem ∧
    b.regs.get .r12 = (s.regs.get .r12) + (48 : Val) ∧
    ∀ g, g ≠ .r12 → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i69Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+3) mem ∧
    b.flags = Flags.sub .q (s.regs.get .r12) (s.regs.get .r14) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump70 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 235 mem) (M : Guard (frameMemory e).read a mem.read) (ht : t = step i70 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 38 else 241) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 241 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (-203) = e.base + addr 38 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (-203)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨38,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 38 else e.base+addr 241} := by
    rw [ht,i70,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i71Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+3) (s.mem.writeSize .q (s.regs.get .r15) (s.regs.get .r13)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i72Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+2) mem ∧
    b.regs.get .rax = 0 ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same] <;> try rfl
  · intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.SrLayout
