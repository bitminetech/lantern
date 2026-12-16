import LanternProofs.X86_64.SeenAddKey.Cell

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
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

def probeLog (e : Env) := [(e.base+addr 60,op60),(e.base+addr 63,op63),(e.base+addr 67,op67),(e.base+addr 69,op69)]
def probeData (m : Memory) (a : Args) (h : Lantern.Reference.Address) : List DataAccess :=
  [⟨false,addr (cell m a h),4⟩]

theorem probe (he : Entry .add m a) (ha : admitted e m a)
    {s60 : Cpu} (b : Row e a m h s60 60) :
    ∃ t, Row e a m (slot m a h) t (if pos m a h = 0 then 76 else 71) ∧
      t.regs.get .rax = addr (pos m a h) ∧ Path e m a s60 t (probeLog e) (probeData m a h) := by
  have H60 := b.live
  obtain ⟨s63,e60⟩ : ∃ t, t = step op60 s60 := ⟨_,rfl⟩
  obtain ⟨H63,v63,r63⟩ := step60 H60 e60
  obtain ⟨s67,e63⟩ : ∃ t, t = step op63 s63 := ⟨_,rfl⟩
  have ptr : s63.regs.get .r11 + s63.regs.get .r9 * 4 = addr (cell m a h) := by
    rw [r63 _ (by decide),v63,b.ix,b.mask,b.table,cell_eq,BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  obtain ⟨H67,v67,r67,acc63⟩ := loadCell ha H63 e63 _ ptr (he.cellFit h)
  obtain ⟨s69,e67⟩ : ∃ t, t = step op67 s67 := ⟨_,rfl⟩
  obtain ⟨H69,r69,flag⟩ := testCell H67 e67 (he.posLt h) v67
  obtain ⟨s71,e69⟩ : ∃ t, t = step op69 s69 := ⟨_,rfl⟩
  obtain ⟨H71,r71⟩ := jumpTo (j := 76) ha H69 .e 5 e69 _ flag
    (by decide) (by cases a.preset <;> decide)
  refine ⟨s71,⟨H71,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r71,r69,r67,r63,v63,v67,b.ix,b.mask,
    b.key,b.seen,b.table,slot,pos]
  intro _ _ run
  have run := prepend ha H69 (loaded ha H69) (enc69 _).1 (enc69 _).2 e69 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H67 (loaded ha H67) (enc67 _).1 (enc67 _).2 e67 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H63 (loaded ha H63) (enc63 _).1 (enc63 _).2 e63 rfl rfl rfl acc63 run
  have run := prepend ha H60 (loaded ha H60) (enc60 _).1 (enc60 _).2 e60 rfl rfl rfl (items := []) rfl run
  exact run

theorem advance (ha : admitted e m a) {s71 : Cpu} (b : Row e a m (slot m a h) s71 71) :
    ∃ t, Row e a m (SeenProbe.next m a h) t 60 ∧ Path e m a s71 t
      [(e.base+addr 71,op71),(e.base+addr 74,op74)] [] := by
  have H71 := b.live
  obtain ⟨s74,e71⟩ : ∃ t, t = step op71 s71 := ⟨_,rfl⟩
  obtain ⟨H74,v74,r74⟩ := step71 H71 e71
  obtain ⟨s76,e74⟩ : ∃ t, t = step op74 s74 := ⟨_,rfl⟩
  obtain ⟨H76,r76⟩ := always (j := 60) ha H74 (-16) e74
    (by decide) (by cases a.preset <;> decide)
  refine ⟨s76,⟨H76,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r76,r74,v74,b.ix,b.mask,
    b.key,b.seen,b.table,SeenProbe.next]
  intro _ _ run
  have run := prepend ha H74 (loaded ha H74) (enc74 _).1 (enc74 _).2 e74 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H71 (loaded ha H71) (enc71 _).1 (enc71 _).2 e71 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenAddKey
