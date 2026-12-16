import LanternProofs.X86_64.SeenSuperset.Prepare

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem jumpTo (ha : admitted e m a) (h : At e s i e.cpu.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,2⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+2) + off = addr j) (bound : j < length a.preset) :
    At e t (if P then j else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  obtain ⟨k,eq⟩ := jump h.self (loaded ha h) cc off ht P flag dist bound
  rw [h.memory] at k
  exact ⟨k,eq⟩

theorem always (ha : admitted e m a) (h : At e s i e.cpu.mem)
    (off : Val) (ht : t = step ⟨.jmp (.rel off),2⟩ s)
    (dist : addr (i+2) + off = addr j) (bound : j < length a.preset) :
    At e t j e.cpu.mem ∧ t.regs = s.regs := by
  have dest : s.rip + addr 2 + off = e.base + addr j := by
    have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 2 + off) = true := by
    rw [dest]
    exact ((loaded ha h).2 ⟨j,by rw [bodySize];exact bound⟩).1
  rw [ht,step_jmp_rel _ _ _ h.live canon]
  exact ⟨⟨h.live,dest,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem compare23 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 23 e.cpu.mem) (eq : t = step op23 s)
    (ptr : s.regs.get .r9 + addr 0 = addr (row m a n+0)) (key : s.regs.get .rax = addr (u64At m (a.selector+0))) :
    At e t 26 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 0 (a.selector+0)) ∧
    accessOf op23 s = [⟨false,addr (row m a n+0),8⟩] := by
  have loc' := ptr
  have stepEq : step op23 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 0)) (s.regs.get .rax) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+0) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 3) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+0)) = addr (u64At m (a.selector+0))) ↔ same m a n 0 (a.selector+0) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op23,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare32 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 32 e.cpu.mem) (eq : t = step op32 s)
    (ptr : s.regs.get .r9 + addr 40 = addr (row m a n+40)) (key : s.regs.get .rax = addr (u64At m (a.selector+8))) :
    At e t 36 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 40 (a.selector+8)) ∧
    accessOf op32 s = [⟨false,addr (row m a n+40),8⟩] := by
  have loc' := ptr
  have stepEq : step op32 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 40)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+40) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+40)) = addr (u64At m (a.selector+8))) ↔ same m a n 40 (a.selector+8) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op32,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare42 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 42 e.cpu.mem) (eq : t = step op42 s)
    (ptr : s.regs.get .r9 + addr 48 = addr (row m a n+48)) (key : s.regs.get .rax = addr (u64At m (a.selector+16))) :
    At e t 46 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 48 (a.selector+16)) ∧
    accessOf op42 s = [⟨false,addr (row m a n+48),8⟩] := by
  have loc' := ptr
  have stepEq : step op42 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 48)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+48) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+48)) = addr (u64At m (a.selector+16))) ↔ same m a n 48 (a.selector+16) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op42,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare52 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 52 e.cpu.mem) (eq : t = step op52 s)
    (ptr : s.regs.get .r9 + addr 56 = addr (row m a n+56)) (key : s.regs.get .rax = addr (u64At m (a.selector+24))) :
    At e t 56 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 56 (a.selector+24)) ∧
    accessOf op52 s = [⟨false,addr (row m a n+56),8⟩] := by
  have loc' := ptr
  have stepEq : step op52 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 56)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+56) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+56)) = addr (u64At m (a.selector+24))) ↔ same m a n 56 (a.selector+24) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op52,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare61 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 61 e.cpu.mem) (eq : t = step op61 s)
    (ptr : s.regs.get .r9 + addr 8 = addr (row m a n+8)) (key : s.regs.get .rax = addr (u64At m (a.root+0))) :
    At e t 65 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 8 (a.root+0)) ∧
    accessOf op61 s = [⟨false,addr (row m a n+8),8⟩] := by
  have loc' := ptr
  have stepEq : step op61 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 8)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+8) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+8)) = addr (u64At m (a.root+0))) ↔ same m a n 8 (a.root+0) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op61,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare71 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 71 e.cpu.mem) (eq : t = step op71 s)
    (ptr : s.regs.get .r9 + addr 16 = addr (row m a n+16)) (key : s.regs.get .rax = addr (u64At m (a.root+8))) :
    At e t 75 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 16 (a.root+8)) ∧
    accessOf op71 s = [⟨false,addr (row m a n+16),8⟩] := by
  have loc' := ptr
  have stepEq : step op71 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 16)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+16) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+16)) = addr (u64At m (a.root+8))) ↔ same m a n 16 (a.root+8) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op71,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare81 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 81 e.cpu.mem) (eq : t = step op81 s)
    (ptr : s.regs.get .r9 + addr 24 = addr (row m a n+24)) (key : s.regs.get .rax = addr (u64At m (a.root+16))) :
    At e t 85 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 24 (a.root+16)) ∧
    accessOf op81 s = [⟨false,addr (row m a n+24),8⟩] := by
  have loc' := ptr
  have stepEq : step op81 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 24)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+24) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+24)) = addr (u64At m (a.root+16))) ↔ same m a n 24 (a.root+16) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op81,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare91 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (live : At e s 91 e.cpu.mem) (eq : t = step op91 s)
    (ptr : s.regs.get .r9 + addr 32 = addr (row m a n+32)) (key : s.regs.get .rax = addr (u64At m (a.root+24))) :
    At e t 95 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a n 32 (a.root+24)) ∧
    accessOf op91 s = [⟨false,addr (row m a n+32),8⟩] := by
  have loc' := ptr
  have stepEq : step op91 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .r9 + addr 32)) (s.regs.get .rax) s.flags)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.rowBounds hn
  have fit : Fits (row m a n+32) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 4) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (row m a n+32)) = addr (u64At m (a.root+24))) ↔ same m a n 32 (a.root+24) := by
      rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op91,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

end Lantern.X86_64.SeenSuperset
