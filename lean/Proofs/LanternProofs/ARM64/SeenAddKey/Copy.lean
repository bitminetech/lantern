import LanternProofs.ARM64.SeenAddKey.Publish

namespace Lantern.ARM64.SeenAddKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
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


structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address)
    (s : State) (i j : Nat) : Prop where
  live : At e a s i
  copy : Copy m a s.mem.read8 j
  seen : get s 0 = addr a.seen
  key : get s 1 = addr a.key
  ptr : get s 7 + (get s 5 <<< 2) = addr (cell m a h)
  count : get s 6 = addr (SeenProbe.count m a)
  out : get s 8 = addr (dest m a)

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [readLog e i (a.key+j),writeLog e (i+1) (dest m a+j)]

attribute [local irreducible] u64At readLE in
theorem copyWord (he : Entry .add m a) (ha : admitted e m a)
    (b : Ready e m a h s i j) (al : j%8=0) (le : j+8 ≤ 32)
    (ld : Enc a.preset i (loadOff 3 1 (addr j)))
    (st : Enc a.preset (i+1) (publish (r 3) 8 (addr j))) :
    ∃ u, Ready e m a h u (i+2) (j+8) ∧ Path e s u (pairLog e m a i j) := by
  have H := b.live
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+j) = x := ⟨_,rfl⟩
  let u := (put s 3 (addr x)).advancePC
  have f : Fragment e s u (readLog e i (a.key+j)) :=
    loadWord (d := 3) (b := 1) (off := j) (v := x) (p := a.key+j)
      ha.1 H.code H.run H.sp H.pc ld (by rw [b.key,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H.read _ (.inr (cwWithin he.keyFit le hj))))
      ((b.copy.source he le).trans val)
  have J : At e a u (i+1) := H.putNext 3 (addr x) (by decide)
  have loc : get u 8 + addr j = addr (dest m a+j) := by
    rw [getNext,getPutOther s 8 3 _ (by decide),b.out,← BitVec.ofNat_add]
  have value : get u 3 = addr x := by rw [getNext,getPutSame _ _ _ (by decide)]
  obtain ⟨g,code,w⟩ := emit ha J.code J.run J.sp (i+1) (r 3) 8 j (dest m a+j) x
    J.pc st loc value (by rw [← val];exact SeenSize.u64At_lt _ _) (he.destWord le) J.write
    (fun _ => he.destByte le)
  let q := (u.setMem (u.mem.write64 (addr (dest m a+j)) (addr x))).advancePC
  have K : At e a q (i+2) := J.afterWord _ _ code
  have wr : Write s.mem.read8 (dest m a+j) x q.mem.read8 := w
  rw [← val] at wr
  refine ⟨q,⟨K,b.copy.extend he al le wr,?_,?_,?_,?_,?_⟩,fun _ _ walk => f _ _ (g _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [q,u,getNext,memGet,getPutOther,
    b.seen,b.key,b.ptr,b.count,b.out]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pairLog e m a 23 0 ++
    pairLog e m a 25 8 ++
    pairLog e m a 27 16 ++
    pairLog e m a 29 24

theorem copyAll (he : Entry .add m a) (ha : admitted e m a) (b : Ready e m a h s 23 0) :
    ∃ u, Ready e m a h u 31 32 ∧ Path e s u (copyLog e m a) := by
  obtain ⟨_,b,f0⟩ := copyWord he ha b (by decide) (by decide) (op _ ⟨23,by decide⟩) (op _ ⟨24,by decide⟩)
  obtain ⟨_,b,f1⟩ := copyWord he ha b (by decide) (by decide) (op _ ⟨25,by decide⟩) (op _ ⟨26,by decide⟩)
  obtain ⟨_,b,f2⟩ := copyWord he ha b (by decide) (by decide) (op _ ⟨27,by decide⟩) (op _ ⟨28,by decide⟩)
  obtain ⟨_,b,f3⟩ := copyWord he ha b (by decide) (by decide) (op _ ⟨29,by decide⟩) (op _ ⟨30,by decide⟩)

  exact ⟨_,b,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ walk)))⟩

end Lantern.ARM64.SeenAddKey
