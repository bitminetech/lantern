import LanternProofs.X86_64.SeenSuperset.Check

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem far (ha : admitted e m a) (h : At e s i e.cpu.mem)
    (off : Val) (ht : t = step ⟨.jmp (.rel off),5⟩ s)
    (dist : addr (i+5) + off = addr j) (bound : j < length a.preset) :
    At e t j e.cpu.mem ∧ t.regs = s.regs := by
  have dest : s.rip + addr 5 + off = e.base + addr j := by
    have fall : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 5 + off) = true := by
    rw [dest]
    exact ((loaded ha h).2 ⟨j,by rw [bodySize];exact bound⟩).1
  rw [ht,step_jmp_rel _ _ _ h.live canon]
  exact ⟨⟨h.live,dest,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


def advanceLog (e : Env) := [(e.base+addr 136,op136),(e.base+addr 143,op143),(e.base+addr 146,op146)]

theorem advance (ha : admitted e m a) (hi : i < count m a) {s136 : Cpu} (b : Row e a m i s136 136) :
    ∃ t, Row e a m (i+1) t 11 ∧ Path e m a s136 t (advanceLog e) [] := by
  have H136 := b.live
  obtain ⟨s143,e136⟩ : ∃ t, t = step op136 s136 := ⟨_,rfl⟩
  obtain ⟨H143,v143,r143⟩ := step136 H136 e136
  obtain ⟨s146,e143⟩ : ∃ t, t = step op143 s143 := ⟨_,rfl⟩
  obtain ⟨H146,v146,r146⟩ := step143 H143 e143
  obtain ⟨s11,e146⟩ : ∃ t, t = step op146 s146 := ⟨_,rfl⟩
  obtain ⟨H11,r11⟩ := far (j := 11) ha H146 (-140) e146 (by decide) (by cases a.preset <;> decide)
  refine ⟨s11,⟨H11,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [r11,r146 _ (by decide),v143,b.ptr,show row m a (i+1) = row m a i + 320 by unfold row;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  · rw [r11,v146,r143 _ (by decide),b.rem,show count m a-i = count m a-(i+1)+1 by omega]
    unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  all_goals try solve | simp (config := {decide := true}) only [r11,r146,r143,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H146 (loaded ha H146) (enc146 _).1 (enc146 _).2 e146 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H143 (loaded ha H143) (enc143 _).1 (enc143 _).2 e143 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H136 (loaded ha H136) (enc136 _).1 (enc136 _).2 e136 rfl rfl rfl (items := []) rfl run
  exact run

def nextLog (e : Env) := [(e.base+addr 131,op131),(e.base+addr 134,op134)]
theorem nextByte (ha : admitted e m a) {s131 : Cpu} (b : ByteRow e a m i j s131 131) :
    ∃ t, ByteRow e a m i (j+1) t 112 ∧ Path e m a s131 t (nextLog e) [] := by
  have H131 := b.live
  obtain ⟨s134,e131⟩ : ∃ t, t = step op131 s131 := ⟨_,rfl⟩
  obtain ⟨H134,v134,r134⟩ := step131 H131 e131
  obtain ⟨s112,e134⟩ : ∃ t, t = step op134 s134 := ⟨_,rfl⟩
  obtain ⟨H112,r112⟩ := always (j := 112) ha H134 (-24) e134 (by decide) (by cases a.preset <;> decide)
  refine ⟨s112,⟨⟨H112,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r112,r134,v134,b.ptr,b.rem,
    b.sel,b.root,b.bits,b.out,b.lim,b.num,addr,BitVec.ofNat_add] <;> rfl
  intro _ _ run
  have run := prepend ha H134 (loaded ha H134) (enc134 _).1 (enc134 _).2 e134 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H131 (loaded ha H131) (enc131 _).1 (enc131 _).2 e131 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenSuperset
