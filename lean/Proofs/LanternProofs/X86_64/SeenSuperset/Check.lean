import LanternProofs.X86_64.SeenSuperset.Byte

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

theorem invertLow (s : Cpu) (y : BitVec 8) (h : s.regs.get .rax = y.setWidth 64) :
    (s.setReg .d .rax (Value.trunc .d (~~~(s.getReg .d .rax)))).getReg .b .rax =
      (~~~(y.setWidth 64) &&& 255#64) := by
  simp only [Cpu.getReg,Cpu.setReg,Regs.get_set_same,h]
  exact (show ∀ y : BitVec 8,
    Value.trunc .b (Value.writeView .d (y.setWidth 64) (Value.trunc .d (~~~Value.trunc .d (y.setWidth 64)))) =
      (~~~(y.setWidth 64) &&& 255#64) by decide) y

def checkLog (e : Env) := [(e.base+addr 117,op117),(e.base+addr 123,op123),(e.base+addr 125,op125),(e.base+addr 129,op129)]
def checkData (m : Memory) (a : Args) (i j : Nat) : List DataAccess :=
  [⟨false,addr (row m a i+64+j),1⟩,⟨false,addr (a.bits+j),1⟩]

theorem checkByte (ha : admitted e m a) {s117 : Cpu} (b : ByteRow e a m i j s117 117) :
    ∃ t, ByteRow e a m i j t (if missing m a i j = 0 then 131 else 136) ∧
      Path e m a s117 t (checkLog e) (checkData m a i j) := by
  have H117 := b.live
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  have loc : s117.regs.get .r9 + s117.regs.get .r11 + 64 = addr (row m a i+64+j) := by
    rw [b.ptr,b.num,show row m a i+64+j = row m a i+j+64 by omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add];rfl
  have acc117 : accessOf op117 s117 = [⟨false,addr (row m a i+64+j),1⟩] := by
    rw [← loc];simp [accessOf,dataAccesses,operandAccess,op117,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 by rfl] <;> rfl
  obtain ⟨s123,e117⟩ : ∃ t, t = step op117 s117 := ⟨_,rfl⟩
  have h117 : At e s123 123 e.cpu.mem ∧ s123.regs.get .rax = (prior m a i j).setWidth 64 ∧
      ∀ r, r ≠ .rax → s123.regs.get r = s117.regs.get r := by
    rw [e117,read117 H117.live,loc,H117.memory,mem]
    refine ⟨H117.same (len := 6) H117.live rfl rfl ?_ rfl rfl,?_,?_⟩
    · intro g hg _ _ _ _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · simp [Cpu.setRip,Cpu.setReg,Regs.get_set_same,Value.writeView_q,prior]
    · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  obtain ⟨H123,v123,r123⟩ := h117
  obtain ⟨s125,e123⟩ : ∃ t, t = step op123 s123 := ⟨_,rfl⟩
  have h123 : At e s125 125 e.cpu.mem ∧
      s125.getReg .b .rax = (~~~((prior m a i j).setWidth 64) &&& 255#64) ∧
      ∀ r, r ≠ .rax → s125.regs.get r = s123.regs.get r := by
    rw [e123,invert123 H123.live]
    refine ⟨H123.same (len := 2) H123.live rfl rfl ?_ rfl rfl,invertLow _ _ v123,?_⟩
    · intro g hg _ _ _ _ _ _ _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  obtain ⟨H125,v125,r125⟩ := h123
  have ptr : s125.regs.get .rcx + s125.regs.get .r11 = addr (a.bits+j) := by
    rw [r125 .rcx (by decide),r125 .r11 (by decide),r123 .rcx (by decide),r123 .r11 (by decide),b.bits,b.num,← BitVec.ofNat_add]
  have acc125 : accessOf op125 s125 = [⟨false,addr (a.bits+j),1⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op125,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 by rfl] <;> rfl
  obtain ⟨s129,e125⟩ : ∃ t, t = step op125 s125 := ⟨_,rfl⟩
  have h125 : At e s129 129 e.cpu.mem ∧ s129.regs = s125.regs ∧
      Cc.eval .ne s129.flags = decide (missing m a i j ≠ 0) := by
    rw [e125,test125 H125.live,ptr,v125,H125.memory]
    refine ⟨H125.same (len := 4) H125.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
    have q : e.cpu.mem.readSize .b (addr (a.bits+j)) = (query m a j).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,query,ha.2.2.memory]
    rw [q]
    exact testZero _ _ _ _
  obtain ⟨H129,r129,flag⟩ := h125
  obtain ⟨s131,e129⟩ : ∃ t, t = step op129 s129 := ⟨_,rfl⟩
  obtain ⟨H131,r131⟩ := jumpTo (j := 136) ha H129 .ne 5 e129 _ flag (by decide) (by cases a.preset <;> decide)
  simp only [ne_eq,ite_not] at H131
  refine ⟨s131,⟨⟨H131,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [r131,r129,r125 .r9 (by decide),r123 .r9 (by decide),b.ptr]
  · rw [r131,r129,r125 .r10 (by decide),r123 .r10 (by decide),b.rem]
  · rw [r131,r129,r125 .rsi (by decide),r123 .rsi (by decide),b.sel]
  · rw [r131,r129,r125 .rdx (by decide),r123 .rdx (by decide),b.root]
  · rw [r131,r129,r125 .rcx (by decide),r123 .rcx (by decide),b.bits]
  · rw [r131,r129,r125 .r8 (by decide),r123 .r8 (by decide),b.out]
  · rw [r131,r129,r125 .rdi (by decide),r123 .rdi (by decide),b.lim]
  · rw [r131,r129,r125 .r11 (by decide),r123 .r11 (by decide),b.num]

  intro _ _ run
  have run := prepend ha H129 (loaded ha H129) (enc129 _).1 (enc129 _).2 e129 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H125 (loaded ha H125) (enc125 _).1 (enc125 _).2 e125 rfl rfl rfl acc125 run
  have run := prepend ha H123 (loaded ha H123) (enc123 _).1 (enc123 _).2 e123 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H117 (loaded ha H117) (enc117 _).1 (enc117 _).2 e117 rfl rfl rfl acc117 run
  exact run

end Lantern.X86_64.SeenSuperset
