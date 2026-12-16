import LanternProofs.X86_64.SeenIndex.Probe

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

def advanceLog (e : Env) := [(e.base+addr 113,op113),(e.base+addr 116,op116)]

theorem advance (ha : admitted e m a) {s113 : Cpu}
    (b : Cursor e a l i (l.slot h) s113 113) (c : Installed m l s113.mem.read T) :
    ∃ u, Cursor e a l i (l.next h) u 103 ∧ Installed m l u.mem.read T ∧
      Path e m a s113 u (advanceLog e) [] := by
  have H113 := b.live
  obtain ⟨s116,e113⟩ : ∃ t, t = step op113 s113 := ⟨_,rfl⟩
  obtain ⟨H116,v116,r116⟩ := step113 H113 e113
  obtain ⟨s118,e116⟩ : ∃ t, t = step op116 s116 := ⟨_,rfl⟩

  obtain ⟨J,r118⟩ := always (j := 103) b.code ha H116 (-15) e116 (by decide) (by cases a.preset <;> decide)
  refine ⟨s118,⟨J.self,by rw [J.memory];exact b.code,?_,?_,?_,?_,?_,?_⟩,by rw [J.memory];exact c,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r118,r116,v116,b.tab,b.mask,b.ptr,b.num,b.lim,b.ix,Layout.next]
  intro _ _ run
  have run := prepend ha H116 (by rw [H116.memory];exact b.code) (enc116 _).1 (enc116 _).2 e116 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H113 (by rw [H113.memory];exact b.code) (enc113 _).1 (enc113 _).2 e113 rfl rfl rfl (items := []) rfl run
  exact run

def putLog (e : Env) := [(e.base+addr 118,op118),(e.base+addr 122,op122),(e.base+addr 126,op126),(e.base+addr 129,op129)]
def putData (l : Layout) (h : Lantern.Reference.Address) : List DataAccess :=
  [⟨true,addr (l.cell (l.slot h).toNat),4⟩]

theorem putKey (hv : Valid l a) (ha : admitted e m a) (hi : i < l.count) {s118 : Cpu}
    (b : Cursor e a l i (l.slot h) s118 118) (c : Installed m l s118.mem.read T) :
    ∃ t, Row e a l (i+1) t 49 ∧ Installed m l t.mem.read (place T (l.slot h).toNat (i+1)) ∧
      Path e m a s118 t (putLog e) (putData l h) := by
  have H118 := b.live
  obtain ⟨s122,e118⟩ : ∃ t, t = step op118 s118 := ⟨_,rfl⟩

  have ptr : s118.regs.get .r11 + s118.regs.get .r9 * 4 = addr (l.cell (l.slot h).toNat) := by
    rw [b.tab,b.ix,slot_eq,BitVec.shiftLeft_eq_mul_twoPow];rfl
  obtain ⟨H122,code,r122,w,acc118⟩ := store118 hv (hv.slotLt h) ha H118 b.code ptr (hv.index32 hi) b.num e118
  obtain ⟨s126,e122⟩ : ∃ t, t = step op122 s122 := ⟨_,rfl⟩
  obtain ⟨H126,v126,r126⟩ := step122 H122 e122
  obtain ⟨s129,e126⟩ : ∃ t, t = step op126 s126 := ⟨_,rfl⟩
  obtain ⟨H129,v129,r129⟩ := step126 H126 e126
  obtain ⟨s131,e129⟩ : ∃ t, t = step op129 s129 := ⟨_,rfl⟩

  obtain ⟨J,r131⟩ := always (j := 49) code ha H129 (-82) e129 (by decide) (by cases a.preset <;> decide)
  refine ⟨s131,⟨J.self,by rw [J.memory];exact code,?_,?_,?_,?_,?_⟩,by rw [J.memory];exact c.set hv (hv.slotLt h) w,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r131,r129,r126,r122,v129,v126,b.tab,b.mask,b.ptr,b.num,b.lim]
  · rw [r131,r129 _ (by decide),v126,r122,b.ptr,row_succ];unfold addr;rw [BitVec.ofNat_add];rfl
  · rw [r131,v129,r126 _ (by decide),r122,b.lim,show l.count-i = l.count-(i+1)+1 by omega]
    unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  intro _ _ run
  have run := prepend ha H129 (by rw [H129.memory];exact code) (enc129 _).1 (enc129 _).2 e129 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H126 (by rw [H126.memory];exact code) (enc126 _).1 (enc126 _).2 e126 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H122 (by rw [H122.memory];exact code) (enc122 _).1 (enc122 _).2 e122 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H118 b.code (enc118 _).1 (enc118 _).2 e118 rfl rfl rfl acc118 run
  exact run

end Lantern.X86_64.SeenIndex
