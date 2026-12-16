import LanternProofs.X86_64.SeenFindKey.Probe

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

def loc (s : Cpu) (j : Nat) := s.regs.get .rdi + s.regs.get .rax + addr j - 32#64

theorem follow (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s71 : Cpu} (b : Row e a m (slot m a h) s71 71) (posVal : s71.regs.get .rax = addr (pos m a h)) :
    ∃ t, Row e a m (slot m a h) t 79 ∧
      (∀ j, loc t j = addr (item m a h+j)) ∧ Path e m a s71 t
      [(e.base+addr 71,op71),(e.base+addr 75,op75)] [⟨false,addr (a.seen+8),8⟩] := by
  have H71 := b.live
  obtain ⟨s75,e71⟩ : ∃ t, t = step op71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,v75,r75⟩ := step71 H71 e71
  obtain ⟨s79,e75⟩ : ∃ t, t = step op75 s75 := ⟨_,rfl⟩
  have ptr : s75.regs.get .rdi + addr 8 = addr (a.seen+8) := by
    rw [r75 _ (by decide),b.seen,← BitVec.ofNat_add]
  have fit := he.geom.extentFits
  have hf : 112 ≤ a.extent := he.geom.fixedFits
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H79,v79,r79⟩ := step75 H75 e75 _ (u64At m (a.seen+8)) ptr
    (by unfold Fits at *;omega) (by rw [mem])
  have acc75 : accessOf op75 s75 = [⟨false,addr (a.seen+8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op75,Ea.addr,Ea.offset] <;> rfl
  refine ⟨s79,⟨H79,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r79,r75,b.ix,b.mask,
    b.key,b.out,b.seen,b.table]
  · intro j
    rw [loc,r79 _ (by decide),r75 _ (by decide),b.seen,v79,v75,posVal,
      show addr (item m a h+j) = addr (item m a h) + addr j from BitVec.ofNat_add ..,item_eq hn]
    unfold keys addr
    rw [BitVec.ofNat_add]
    bv_omega
  intro _ _ run
  have run := prepend ha H75 (loaded ha H75) (enc75 _).1 (enc75 _).2 e75 rfl rfl rfl acc75 run
  have run := prepend ha H71 (loaded ha H71) (enc71 _).1 (enc71 _).2 e71 rfl rfl rfl (items := []) rfl run
  exact run

theorem compare82 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (live : At e s 82 e.cpu.mem) (eq : t = step op82 s)
    (ptr : loc s 0 = addr (item m a h+0)) (key : s.regs.get .rcx = addr (u64At m (a.key+0))) :
    At e t 87 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a h 0) ∧
    accessOf op82 s = [⟨false,addr (item m a h+0),8⟩] := by
  have loc' : s.regs.get .rdi + s.regs.get .rax + (-32#64) = addr (item m a h+0) := by
    rw [← ptr,loc]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have stepEq : step op82 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .rax + (-32#64))) (s.regs.get .rcx) s.flags)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.itemBounds hn
  have fit : Fits (item m a h+0) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 5) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (item m a h+0)) = addr (u64At m (a.key+0))) ↔ same m a h 0 := by
      rw [← BitVec.toNat_inj,word,word,same,eq_comm]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op82,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare93 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (live : At e s 93 e.cpu.mem) (eq : t = step op93 s)
    (ptr : loc s 8 = addr (item m a h+8)) (key : s.regs.get .rcx = addr (u64At m (a.key+8))) :
    At e t 98 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a h 8) ∧
    accessOf op93 s = [⟨false,addr (item m a h+8),8⟩] := by
  have loc' : s.regs.get .rdi + s.regs.get .rax + (-24#64) = addr (item m a h+8) := by
    rw [← ptr,loc]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have stepEq : step op93 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .rax + (-24#64))) (s.regs.get .rcx) s.flags)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.itemBounds hn
  have fit : Fits (item m a h+8) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 5) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (item m a h+8)) = addr (u64At m (a.key+8))) ↔ same m a h 8 := by
      rw [← BitVec.toNat_inj,word,word,same,eq_comm]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op93,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare104 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (live : At e s 104 e.cpu.mem) (eq : t = step op104 s)
    (ptr : loc s 16 = addr (item m a h+16)) (key : s.regs.get .rcx = addr (u64At m (a.key+16))) :
    At e t 109 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .ne t.flags = decide (¬same m a h 16) ∧
    accessOf op104 s = [⟨false,addr (item m a h+16),8⟩] := by
  have loc' : s.regs.get .rdi + s.regs.get .rax + (-16#64) = addr (item m a h+16) := by
    rw [← ptr,loc]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have stepEq : step op104 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .rax + (-16#64))) (s.regs.get .rcx) s.flags)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.itemBounds hn
  have fit : Fits (item m a h+16) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 5) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have eqv : (addr (u64At m (item m a h+16)) = addr (u64At m (a.key+16))) ↔ same m a h 16 := by
      rw [← BitVec.toNat_inj,word,word,same,eq_comm]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op104,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem compare115 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (live : At e s 115 e.cpu.mem) (eq : t = step op115 s)
    (ptr : loc s 24 = addr (item m a h+24)) (key : s.regs.get .rcx = addr (u64At m (a.key+24))) :
    At e t 120 e.cpu.mem ∧ t.regs = s.regs ∧
    Cc.eval .e t.flags = decide (same m a h 24) ∧
    accessOf op115 s = [⟨false,addr (item m a h+24),8⟩] := by
  have loc' : s.regs.get .rdi + s.regs.get .rax + (-8#64) = addr (item m a h+24) := by
    rw [← ptr,loc]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have stepEq : step op115 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q
      (s.regs.get .rdi + s.regs.get .rax + (-8#64))) (s.regs.get .rcx) s.flags)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,live.live]
    simp [X86.step,op115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl
  have hf := he.geom.extentFits
  have hi := he.itemBounds hn
  have fit : Fits (item m a h+24) 8 := by unfold Fits at *;omega
  rw [eq,stepEq,loc',live.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.2.memory fit,key]
  refine ⟨live.same (len := 5) live.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · change Cc.e.eval (Flags.sub .q _ _ _) = _
    have eqv : (addr (u64At m (item m a h+24)) = addr (u64At m (a.key+24))) ↔ same m a h 24 := by
      rw [← BitVec.toNat_inj,word,word,same,eq_comm]
    simp only [cc_eq,eqv,decide_not]
  · rw [← loc'];simp [accessOf,dataAccesses,operandAccess,op115,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> rfl

end Lantern.X86_64.SeenFindKey
