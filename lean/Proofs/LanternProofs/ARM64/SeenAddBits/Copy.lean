import LanternProofs.ARM64.SeenAddBits.Prepare

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [readLog e i (source a j),writeLog e (i+1) (dest m a+j)]

attribute [local irreducible] u64At readLE in
theorem copyWord (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a s i j) (al : j%8=0) (le : j+8 ≤ 64)
    (base off : Nat) (pt : get s base + addr off = addr (source a j))
    (allow : ∀ q, Within (source a j) 8 q → Readable a q)
    (ld : Enc a.preset i (loadOff 9 base (addr off)))
    (st : Enc a.preset (i+1) (publish (r 9) 7 (addr j))) :
    ∃ u, Moving e m a u (i+2) (j+8) ∧ get u 9 = addr (u64At m (source a j)) ∧
      Path e s u (pairLog e m a i j) := by
  have H := b.live
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a j) = x := ⟨_,rfl⟩
  let u := (put s 9 (addr x)).advancePC
  have f : Fragment e s u (readLog e i (source a j)) :=
    loadWord (d := 9) (b := base) (off := off) (v := x) (p := source a j)
      ha.1 H.code H.run H.sp H.pc ld pt
      (canRead8_of_canRead1 _ _ (fun _ hj => H.read _ (allow _ (by unfold addr;rw [← BitVec.ofNat_add];exact inRange (he.sourceInfo al le).1 hj))))
      ((b.copy.read he al le).trans val)
  have J : At e a u (i+1) := H.putNext 9 (addr x) (by decide)
  have loc : get u 7 + addr j = addr (dest m a+j) := by
    rw [getNext,getPutOther s 7 9 _ (by decide),b.ptr,← BitVec.ofNat_add]
  have value : get u 9 = addr x := by rw [getNext,getPutSame _ _ _ (by decide)]
  have le' : j+8 ≤ 320 := by omega
  obtain ⟨g,code,w⟩ := emit ha J.code J.run J.sp (i+1) (r 9) 7 j (dest m a+j) x
    J.pc st loc value (by rw [← val];exact SeenSize.u64At_lt _ _) (he.destWord le') J.write
    (fun _ => he.destByte le')
  let q := (u.setMem (u.mem.write64 (addr (dest m a+j)) (addr x))).advancePC
  have K : At e a q (i+2) := J.afterWord _ _ code
  have wr : Write s.mem.read8 (dest m a+j) x q.mem.read8 := w
  rw [← val] at wr
  refine ⟨q,⟨K,b.copy.extend he al le wr,?_,?_,?_,?_⟩,?_,fun _ _ walk => f _ _ (g _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [q,u,getNext,memGet,getPutOther,getPutSame,
    b.sel,b.root,b.bits,b.ptr,val]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pairLog e m a 7 0 ++
  pairLog e m a 9 8 ++
  pairLog e m a 11 16 ++
  pairLog e m a 13 24 ++
  pairLog e m a 15 32 ++
  pairLog e m a 17 40 ++
  pairLog e m a 19 48 ++
  pairLog e m a 21 56

theorem copyAll (he : Entry m a) (ha : admitted e m a) (b0 : Moving e m a s 7 0) :
    ∃ t, Moving e m a t 23 64 ∧ get t 9 = addr (u64At m (a.selector+24)) ∧
      Path e s t (copyLog e m a) := by
  obtain ⟨s1,b1,_,f0⟩ := copyWord he ha b0 (by decide) (by decide) 1 0
    (by rw [b0.sel,← BitVec.ofNat_add];rfl)
    (by intro q h;right;left;change Within (a.selector+0) 8 q at h;unfold Within at *;omega)
    (op _ ⟨7,by decide⟩) (op _ ⟨8,by decide⟩)
  obtain ⟨s2,b2,_,f1⟩ := copyWord he ha b1 (by decide) (by decide) 2 0
    (by rw [b1.root,← BitVec.ofNat_add];rfl)
    (by intro q h;right;right;left;change Within (a.root+0) 8 q at h;unfold Within at *;omega)
    (op _ ⟨9,by decide⟩) (op _ ⟨10,by decide⟩)
  obtain ⟨s3,b3,_,f2⟩ := copyWord he ha b2 (by decide) (by decide) 2 8
    (by rw [b2.root,← BitVec.ofNat_add];rfl)
    (by intro q h;right;right;left;change Within (a.root+8) 8 q at h;unfold Within at *;omega)
    (op _ ⟨11,by decide⟩) (op _ ⟨12,by decide⟩)
  obtain ⟨s4,b4,_,f3⟩ := copyWord he ha b3 (by decide) (by decide) 2 16
    (by rw [b3.root,← BitVec.ofNat_add];rfl)
    (by intro q h;right;right;left;change Within (a.root+16) 8 q at h;unfold Within at *;omega)
    (op _ ⟨13,by decide⟩) (op _ ⟨14,by decide⟩)
  obtain ⟨s5,b5,_,f4⟩ := copyWord he ha b4 (by decide) (by decide) 2 24
    (by rw [b4.root,← BitVec.ofNat_add];rfl)
    (by intro q h;right;right;left;change Within (a.root+24) 8 q at h;unfold Within at *;omega)
    (op _ ⟨15,by decide⟩) (op _ ⟨16,by decide⟩)
  obtain ⟨s6,b6,_,f5⟩ := copyWord he ha b5 (by decide) (by decide) 1 8
    (by rw [b5.sel,← BitVec.ofNat_add];rfl)
    (by intro q h;right;left;change Within (a.selector+8) 8 q at h;unfold Within at *;omega)
    (op _ ⟨17,by decide⟩) (op _ ⟨18,by decide⟩)
  obtain ⟨s7,b7,_,f6⟩ := copyWord he ha b6 (by decide) (by decide) 1 16
    (by rw [b6.sel,← BitVec.ofNat_add];rfl)
    (by intro q h;right;left;change Within (a.selector+16) 8 q at h;unfold Within at *;omega)
    (op _ ⟨19,by decide⟩) (op _ ⟨20,by decide⟩)
  obtain ⟨s8,b8,v,f7⟩ := copyWord he ha b7 (by decide) (by decide) 1 24
    (by rw [b7.sel,← BitVec.ofNat_add];rfl)
    (by intro q h;right;left;change Within (a.selector+24) 8 q at h;unfold Within at *;omega)
    (op _ ⟨21,by decide⟩) (op _ ⟨22,by decide⟩)
  exact ⟨s8,b8,v,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (walk))))))))⟩

end Lantern.ARM64.SeenAddBits
