import LanternProofs.X86_64.StateCacheInit.Invoke
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

def adjust (s : Cpu) (increase : Bool) (old : Val) : Cpu :=
  if increase then setSp (s.setFlags (Flags.add .q old 40 s.flags)) (old + 40) 4
  else setSp (s.setFlags (Flags.sub .q old 40 s.flags)) (old - 40) 4

theorem reserveStep (s : Cpu) (h : s.ms = none) :
    X86.step i0 s = adjust s false (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.subResult, getReg_q, adjust, setSp, put]

theorem releaseStep (s : Cpu) (h : s.ms = none) :
    X86.step i19 s = adjust s true (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q, adjust, setSp, put]

theorem i1Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i1 s) :
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rdi)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i2Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i2 s) :
    At e b (i+5) (s.mem.writeSize .q (s.regs.get .rsp + 8) (s.regs.get .rsi)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i3Write {mem : Mem} (a : Args)
    (h : At e s 13 mem) (hb : b = step (i3 (displacement e a)) s) :
    At e b (13+7) mem ∧
    b.regs.get .rsi = addr a.table ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (13+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · change s.rip + 7#64 + displacement e a = _
    rw [h.pc,displacement];bv_omega
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i4Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdx = (s.regs.get .rsp + 16) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i5Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i5 s) :
    At e b (i+2) mem ∧
    b.regs.get .rcx = 0 ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i7Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+4) mem ∧
    b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .rsp)) ∧
    ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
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
    At e b (i+5) mem ∧
    b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .rsp + 8)) ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i9Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i9 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsp + 16)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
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
    b.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi)) (s.regs.get .rax) s.flags ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl⟩

theorem jump11 {s t : Cpu}
    {mem : Mem} (ha : admitted e m a) (h : At e s 49 mem) (M : Frame e a mem) (ht : t = step i11 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 92 else 51) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 51 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (41) = e.base + addr 92 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (41)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨92,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 92 else e.base+addr 51} := by
    rw [ht,i11,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨?_,h.sp,h.live,h.memory,?_,h.df⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem i12Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+3) mem ∧
    b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi)) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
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
    At e b (i+4) (s.mem.writeSize .q (s.regs.get .rsi + 8) (s.regs.get .rax)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i14Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+8) (s.mem.writeSize .q (s.regs.get .rsi + 16) (0 : Val)) ∧
    b.regs = s.regs := by
  have pc : s.rip + addr 8 = e.base + addr (i+8) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  first | exact ⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩ | exact ⟨⟨pc,h.sp,h.live,rfl,h.fp,h.df⟩,rfl⟩

theorem i15Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+4) mem ∧
    b.regs.get .rcx = (s.regs.get .rsi + 24) ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i16Write {mem : Mem} (a : Args)
    (h : At e s 70 mem) (hb : b = step (i16 (displacement e a)) s) :
    At e b (70+7) mem ∧
    b.regs.get .rsi = addr a.table ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (70+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · change s.rip + 7#64 + (displacement e a - 57) = _
    rw [h.pc,displacement];bv_omega
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i17Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+5) mem ∧
    b.regs.get .rdx = (s.regs.get .rsp + 16) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i21Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+5) mem ∧
    b.regs.get .rax = (1) ∧
    ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · rfl
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

def leave19 (e : Env) : Log := [(e.base+addr 87,i19),(e.base+addr 91,i20)]

theorem exitPath19 (ha : admitted e m a) (h : At e s 87 s.mem) (fr : Frame e a s.mem)
    (keep : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (result : spec.result m a (s.regs.get .rax).toNat s.mem.read) :
    Runs e m a s (leave19 e) [⟨false,sp e,8⟩] [] := by
  let pre := adjust s true (slot e 40)
  have loaded : bytesLoaded (imageBytes (displacement e a)) e.base s.mem :=
    preserveLoaded ha (fun q hq => fr.outside q (fun hw => ha.2.dataApart q hw hq)
      (fun hs => (ha.2.stackApart q hs).1 hq)) (loadBytes ha)
  have next : step i19 s = pre := by rw [releaseStep _ h.live,h.sp]
  have pc : pre.rip = e.base + addr 91 := by
    change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have before : pre.regs.get .rsp = sp e := by
    change (put (s.setFlags _) .rsp (slot e 40 + 40) 4).regs.get .rsp = _
    rw [putRegSame];unfold slot;bv_omega
  have same (g : GPR) (hg : g ≠ .rsp) : pre.regs.get g = s.regs.get g :=
    putRegOther _ _ _ _ _ hg
  let final := returned pre (retAddr e)
  have last : step i20 pre = final :=
    retStep pre h.live _ (by rw [before];exact fr.word) ha.2.returnCanonical
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, h.df.trans ha.2.direction⟩, h.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) before)
    · intro g member
      have rg : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at member
      exact (setRegOther _ _ _ _ rg).trans ((same _ rg).trans (keep g member))
  have value : final.regs.get .rax = s.regs.get .rax :=
    (setRegOther pre .rsp .rax (pre.regs.get .rsp + 8) (by decide)).trans (same .rax (by decide))
  refine (prepend ha h.live h.pc loaded (op:=i19) rfl (by decide) next.symm rfl rfl rfl
    (items:=[]) rfl (heightAt h.sp (by decide))) (rest:=[(e.base+addr 91,i20)])
    (acc:=[⟨false,sp e,8⟩]) ?_
  refine ⟨final,?_,rfl,preserved,?_,?_,?_,rfl,?_⟩
  · rw [← pc, ← last]
    exact .step h.live (encodedFetch ha.1 (s:=pre) (i:=i20) loaded pc rfl
      (by rw [bodySize]; decide)) (.nil _)
  · rw [value];exact result
  · exact fun q hw hs => (fr.outside q hw hs).trans (ha.2.memory q)
  · change [DataAccess.mk false (pre.regs.get .rsp) 8] = _
    rw [before]
  · intro x hx
    change x ∈ [(pre,i20)] at hx
    rw [List.mem_singleton.mp hx]
    exact heightAt (n:=0) (by simpa [slot] using before) (by decide)

def leave22 (e : Env) : Log := [(e.base+addr 97,i22),(e.base+addr 101,i23)]

theorem exitPath22 (ha : admitted e m a) (h : At e s 97 s.mem) (fr : Frame e a s.mem)
    (keep : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (result : spec.result m a (s.regs.get .rax).toNat s.mem.read) :
    Runs e m a s (leave22 e) [⟨false,sp e,8⟩] [] := by
  let pre := adjust s true (slot e 40)
  have loaded : bytesLoaded (imageBytes (displacement e a)) e.base s.mem :=
    preserveLoaded ha (fun q hq => fr.outside q (fun hw => ha.2.dataApart q hw hq)
      (fun hs => (ha.2.stackApart q hs).1 hq)) (loadBytes ha)
  have next : step i22 s = pre := by rw [releaseStep _ h.live,h.sp]
  have pc : pre.rip = e.base + addr 101 := by
    change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have before : pre.regs.get .rsp = sp e := by
    change (put (s.setFlags _) .rsp (slot e 40 + 40) 4).regs.get .rsp = _
    rw [putRegSame];unfold slot;bv_omega
  have same (g : GPR) (hg : g ≠ .rsp) : pre.regs.get g = s.regs.get g :=
    putRegOther _ _ _ _ _ hg
  let final := returned pre (retAddr e)
  have last : step i23 pre = final :=
    retStep pre h.live _ (by rw [before];exact fr.word) ha.2.returnCanonical
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, h.df.trans ha.2.direction⟩, h.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) before)
    · intro g member
      have rg : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at member
      exact (setRegOther _ _ _ _ rg).trans ((same _ rg).trans (keep g member))
  have value : final.regs.get .rax = s.regs.get .rax :=
    (setRegOther pre .rsp .rax (pre.regs.get .rsp + 8) (by decide)).trans (same .rax (by decide))
  refine (prepend ha h.live h.pc loaded (op:=i22) rfl (by decide) next.symm rfl rfl rfl
    (items:=[]) rfl (heightAt h.sp (by decide))) (rest:=[(e.base+addr 101,i23)])
    (acc:=[⟨false,sp e,8⟩]) ?_
  refine ⟨final,?_,rfl,preserved,?_,?_,?_,rfl,?_⟩
  · rw [← pc, ← last]
    exact .step h.live (encodedFetch ha.1 (s:=pre) (i:=i23) loaded pc rfl
      (by rw [bodySize]; decide)) (.nil _)
  · rw [value];exact result
  · exact fun q hw hs => (fr.outside q hw hs).trans (ha.2.memory q)
  · change [DataAccess.mk false (pre.regs.get .rsp) 8] = _
    rw [before]
  · intro x hx
    change x ∈ [(pre,i23)] at hx
    rw [List.mem_singleton.mp hx]
    exact heightAt (n:=0) (by simpa [slot] using before) (by decide)

end Lantern.X86_64.StateCacheInit
