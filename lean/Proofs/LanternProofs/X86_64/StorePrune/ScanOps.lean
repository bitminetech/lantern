import LanternProofs.X86_64.StorePrune.Initialize

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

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

private theorem exec88 (live : s.ms = none) (ht : t = step i88 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r13 = s.regs.get .r13 - 1) ∧ ∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op88 (ha : Admitted e m a) (h : At e 88 s) :
    ∃ t, At e 91 t ∧ Segment e s t [entry e 88 i88] [] ∧
      t.regs.get .r13 = s.regs.get .r13 - 1 ∧ (∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i88 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec88 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i88 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec91 (e : Setup) (live : s.ms = none) (ht : t = step (i91 e.pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .r13 * (if e.pr = .mainnet then 576 else 328)) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,mulExact]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op91 (ha : Admitted e m a) (h : At e 91 s) :
    ∃ t, At e 98 t ∧ Segment e s t [entry e 91 (i91 e.pr)] [] ∧
      t.regs.get .rdi = s.regs.get .r13 * (if e.pr = .mainnet then 576 else 328) ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step (i91 e.pr) s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec91 e h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready (i91 e.pr) rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec98 (live : s.ms = none) (ht : t = step i98 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op98 (ha : Admitted e m a) (h : At e 98 s) :
    ∃ t, At e 101 t ∧ Segment e s t [entry e 98 i98] [] ∧
      t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14 ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i98 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec98 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i98 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec101 (live : s.ms = none) (ht : t = step i101 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i101,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op101 (ha : Admitted e m a) (h : At e 101 s) (r : Read a p)
    (loc : s.regs.get .rdi = addr p) :
    ∃ t, At e 104 t ∧ Segment e s t [entry e 101 i101] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i101 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i101,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i101 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec101 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i101 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec104 (live : s.ms = none) (ht : t = step i104 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ne t.flags = true ↔
        s.regs.get .rax ≠ s.mem.readSize .q (s.regs.get .rsi)) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op104 (ha : Admitted e m a) (h : At e 104 s)
    (r : Read a p) (loc : s.regs.get .rsi = addr p)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rax ≠ addr (u64At s.mem.read p)) ↔ flag) :
    ∃ t, At e (if flag then 79 else 109) t ∧
      Segment e s t [entry e 104 i104,entry e 107 i107] [rd p 8] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i104 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i104 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec104 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i104 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[rd p 8]) acc
  rw [loc,readWord r.fit rfl] at cc
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ne (-30) (n:=2) (j:=79)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec109 (live : s.ms = none) (ht : t = step i109 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 8)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i109,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op109 (ha : Admitted e m a) (h : At e 109 s) (r : Read a p)
    (loc : s.regs.get .rdi + 8 = addr p) :
    ∃ t, At e 113 t ∧ Segment e s t [entry e 109 i109] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i109 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i109,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i109 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec109 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i109 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec113 (live : s.ms = none) (ht : t = step i113 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ne t.flags = true ↔
        s.regs.get .rax ≠ s.mem.readSize .q (s.regs.get .rsi + 8)) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op113 (ha : Admitted e m a) (h : At e 113 s)
    (r : Read a p) (loc : s.regs.get .rsi + 8 = addr p)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rax ≠ addr (u64At s.mem.read p)) ↔ flag) :
    ∃ t, At e (if flag then 79 else 119) t ∧
      Segment e s t [entry e 113 i113,entry e 117 i117] [rd p 8] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i113 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i113 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec113 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i113 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[rd p 8]) acc
  rw [loc,readWord r.fit rfl] at cc
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ne (-40) (n:=2) (j:=79)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec119 (live : s.ms = none) (ht : t = step i119 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 16)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i119,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op119 (ha : Admitted e m a) (h : At e 119 s) (r : Read a p)
    (loc : s.regs.get .rdi + 16 = addr p) :
    ∃ t, At e 123 t ∧ Segment e s t [entry e 119 i119] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i119 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i119,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i119 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec119 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i119 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec123 (live : s.ms = none) (ht : t = step i123 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ne t.flags = true ↔
        s.regs.get .rax ≠ s.mem.readSize .q (s.regs.get .rsi + 16)) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i123,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op123 (ha : Admitted e m a) (h : At e 123 s)
    (r : Read a p) (loc : s.regs.get .rsi + 16 = addr p)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rax ≠ addr (u64At s.mem.read p)) ↔ flag) :
    ∃ t, At e (if flag then 79 else 129) t ∧
      Segment e s t [entry e 123 i123,entry e 127 i127] [rd p 8] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i123 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i123,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i123 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec123 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i123 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[rd p 8]) acc
  rw [loc,readWord r.fit rfl] at cc
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ne (-50) (n:=2) (j:=79)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec129 (live : s.ms = none) (ht : t = step i129 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 24)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op129 (ha : Admitted e m a) (h : At e 129 s) (r : Read a p)
    (loc : s.regs.get .rdi + 24 = addr p) :
    ∃ t, At e 133 t ∧ Segment e s t [entry e 129 i129] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i129 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i129 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec129 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i129 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec133 (live : s.ms = none) (ht : t = step i133 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ne t.flags = true ↔
        s.regs.get .rax ≠ s.mem.readSize .q (s.regs.get .rsi + 24)) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i133,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op133 (ha : Admitted e m a) (h : At e 133 s)
    (r : Read a p) (loc : s.regs.get .rsi + 24 = addr p)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rax ≠ addr (u64At s.mem.read p)) ↔ flag) :
    ∃ t, At e (if flag then 79 else 139) t ∧
      Segment e s t [entry e 133 i133,entry e 137 i137] [rd p 8] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i133 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i133 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec133 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i133 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[rd p 8]) acc
  rw [loc,readWord r.fit rfl] at cc
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ne (-60) (n:=2) (j:=79)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

end Lantern.Proofs.X86_64.StorePrune
