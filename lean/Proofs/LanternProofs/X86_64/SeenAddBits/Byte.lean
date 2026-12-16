import LanternProofs.X86_64.SeenAddBits.Bounds

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem read107 {s : Cpu} (h : s.ms = none) :
    X86.step op107 s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .rcx + s.regs.get .r10)).setWidth 64)).setRip (s.rip + 5) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax { base := some .rcx, index := some .r10 } 5 rfl
  rw [op107,h']
  simp [Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,Cpu.setReg,Cpu.setRip,Value.writeView_q]


theorem fetchByte (he : Entry m a) (ha : admitted e m a) (hi : i < span a)
    (b : Cursor e m a i s 107) :
    ∃ t, Cursor e m a i t 112 ∧ (t.regs.get .rax).setWidth 8 = payload m a i ∧
      Path e m a s t [(e.base+addr 107,op107)] [⟨false,addr (a.bits+i),1⟩] := by
  have H := b.live
  have loc : s.regs.get .rcx + s.regs.get .r10 = addr (a.bits+i) := by
    rw [b.bits,b.num,← BitVec.ofNat_add]
  have acc : accessOf op107 s = [⟨false,addr (a.bits+i),1⟩] := by
    rw [← loc];simp [accessOf,dataAccesses,operandAccess,op107,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 by rfl] <;> rfl
  obtain ⟨t,eq⟩ : ∃ t, t = step op107 s := ⟨_,rfl⟩
  have ht : At e t 112 s.mem ∧ (t.regs.get .rax).setWidth 8 = payload m a i ∧
      ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r := by
    rw [eq,read107 H.live,loc,b.progress.read he hi]
    refine ⟨H.same (len := 5) H.live rfl rfl ?_ rfl rfl,?_,?_⟩
    · intro g hg _ _ _ _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · simp [Cpu.setRip,Cpu.setReg,Regs.get_set_same,Value.writeView_q]
    · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  obtain ⟨K,v,r⟩ := ht
  refine ⟨t,⟨K.self,by rw [K.memory];exact b.code,by rw [K.memory];exact b.progress,?_,?_,?_,?_⟩,
    v,fun _ _ run => prepend ha H b.code (enc107 _).1 (enc107 _).2 eq rfl rfl rfl acc run⟩
  all_goals rw [r _ (by decide)]; first | exact b.ptr | exact b.num | exact b.lim | exact b.bits

theorem emitStep (h : s.ms = none) :
    step op112 s = (s.writeMem .b (s.regs.get .r9 + s.regs.get .r10 + 64)
      (s.getReg .b .rax)).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op112,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    show Scale.s1.toVal = 1 from rfl] <;> rfl

theorem emitValue (s : Cpu) (p : Val) :
    (s.mem.writeSize .b p (s.getReg .b .rax)).read p = (s.regs.get .rax).setWidth 8 := by
  simp [Cpu.getReg,Mem.writeSize,Mem.writeN,Mem.write,Mem.read,
    Value.trunc,Size.bytes,show Size.b.mask.setWidth 8 = BitVec.allOnes 8 from rfl]
  <;> exact (show ∀ z : BitVec 8, z &&& 255#8 = z by decide) _

end Lantern.X86_64.SeenAddBits
