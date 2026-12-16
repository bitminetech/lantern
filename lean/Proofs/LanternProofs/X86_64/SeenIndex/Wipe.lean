import LanternProofs.X86_64.SeenIndex.Prepare

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}

def wipeLog (e : Env) := [(e.base+addr 19,op19),(e.base+addr 22,op22),(e.base+addr 30,op30)]
def wipeData (l : Layout) (i : Nat) : List DataAccess := [⟨true,addr (l.cell i),4⟩]

theorem wipe (hv : Valid l a) (ha : admitted e m a) (hi : i < l.slots) {s19 : Cpu}
    (b : Clear e a l (i+1) s19 19) (c : Cleared m l s19.mem.read (i+1) l.slots) :
    ∃ u, Clear e a l i u 14 ∧ Cleared m l u.mem.read i l.slots ∧ Path e m a s19 u (wipeLog e) (wipeData l i) := by
  have H19 := b.live
  obtain ⟨s22,e19⟩ : ∃ t, t = step op19 s19 := ⟨_,rfl⟩
  obtain ⟨H22,v22,r22⟩ := step19 H19 e19
  obtain ⟨s30,e22⟩ : ∃ t, t = step op22 s22 := ⟨_,rfl⟩

  have value : s22.regs.get .rcx = addr i := by rw [v22,b.num,addr,BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  have ptr : s22.regs.get .r11 + s22.regs.get .rcx * 4 = addr (l.cell i) := by
    rw [value,r22 _ (by decide),b.tab,cell_eq,BitVec.shiftLeft_eq_mul_twoPow];rfl
  have code : bytesLoaded (imageBytes a.preset) e.base s22.mem := by rw [H22.memory];exact b.code
  obtain ⟨H30,newCode,r30,w,acc22⟩ := store22 hv hi ha H22.self code ptr e22
  obtain ⟨s32,e30⟩ : ∃ t, t = step op30 s30 := ⟨_,rfl⟩

  obtain ⟨J,r32⟩ := always (j := 14) newCode ha H30 (-18) e30 (by decide) (by cases a.preset <;> decide)
  refine ⟨s32,⟨J.self,by rw [J.memory];exact newCode,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [r32,r30,r22 _ (by decide),b.seen]
  · rw [r32,r30,r22 _ (by decide),b.lim]
  · rw [r32,r30,r22 _ (by decide),b.tab]
  · rw [r32,r30,value]
  · rw [J.memory]
    rw [H22.memory] at w
    exact c.down hv hi w
  intro _ _ run
  have run := prepend ha H30 newCode (enc30 _).1 (enc30 _).2 e30 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H22 code (enc22 _).1 (enc22 _).2 e22 rfl rfl rfl acc22 run
  exact prepend ha H19 b.code (enc19 _).1 (enc19 _).2 e19 rfl rfl rfl (items := []) rfl run

end Lantern.X86_64.SeenIndex
