import LanternProofs.ARM64.SeenIndex.Probe

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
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


variable {l : Layout} {T : Index}

def advanceLog (e : Env) := [quiet e 29, quiet e 30]

theorem advance (ha : admitted e m a) {s29 : State}
    (b : Cursor e a l i (l.slot h) s29 29) (c : Installed m l s29.mem.read8 T) :
    ∃ u, Cursor e a l i (l.next h) u 26 ∧ Installed m l u.mem.read8 T ∧
      Path e s29 u (advanceLog e) := by
  have H29 := b.live
  let s30 := (put s29 6 (l.next h)).advancePC
  have f29 : Fragment e s29 s30 (quiet e 29) := by
    apply one (op := immOp .ADD 6 6 1) ha.1 (op _ ⟨29,by decide⟩) H29.code H29.run H29.pc rfl rfl
    · rw [stepPtr,b.ix];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩
  have H30 : At e a s30 30 := H29.putNext _ _ (by decide)
  let t := s30.setPC (pcAt e 26)
  have f30 : Fragment e s30 t (quiet e 30) := by
    apply one (op := .b (-16)) ha.1 (op _ ⟨30,by decide⟩) H30.code H30.run H30.pc rfl rfl
    · exact congrArg s30.setPC (pcForward H30.pc (-16) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩

  refine ⟨t,⟨H30.jump 26,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ _ walk => f29 _ _ (f30 _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [t,s30,regPC,getNext,getPutOther,getPutSame,b.mask,b.tab,b.ptr,b.lim,b.num,b.mul]

def putLog (e : Env) (l : Layout) (h : Lantern.Reference.Address) :=
  [indexLog e 31 (l.cell (l.slot h).toNat),quiet e 32,quiet e 33]

theorem putKey (hv : Valid l a) (ha : admitted e m a) (hi : i < l.count) {s31 : State}
    (b : Cursor e a l i (l.slot h) s31 31) (c : Installed m l s31.mem.read8 T) :
    ∃ t, Row e a l (i+1) t 16 ∧ Installed m l t.mem.read8 (place T (l.slot h).toNat (i+1)) ∧
      Path e s31 t (putLog e l h) := by
  obtain ⟨f31,H32,w⟩ := store31 hv ha (hv.slotLt h) b.live
    (by rw [b.tab,b.ix,slot_eq]) (hv.index32 hi) b.num
  let s32 := (s31.setMem (s31.mem.write32 (addr (l.cell (l.slot h).toNat)) ((addr (i+1)).setWidth 32))).advancePC
  change At e a s32 32 at H32
  let s33 := (put s32 3 (addr (l.row (i+1)))).advancePC
  have f32 : Fragment e s32 s33 (quiet e 32) := by
    apply one (op := immOp .ADD 3 3 32) ha.1 (op _ ⟨32,by decide⟩) H32.code H32.run H32.pc rfl rfl
    · rw [stepPtr,show get s32 3 = addr (l.row i) from b.ptr];unfold s33;rw [row_succ];unfold addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩
  have H33 : At e a s33 33 := H32.putNext _ _ (by decide)
  let t := s33.setPC (pcAt e 16)
  have f33 : Fragment e s33 t (quiet e 33) := by
    apply one (op := .b (-68)) ha.1 (op _ ⟨33,by decide⟩) H33.code H33.run H33.pc rfl rfl
    · exact congrArg s33.setPC (pcForward H33.pc (-68) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩

  refine ⟨t,⟨H33.jump 16,?_,?_,?_,?_,?_,?_⟩,c.set hv (hv.slotLt h) w,fun _ _ walk => f31 _ _ (f32 _ _ (f33 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [t,s33,s32,regPC,getNext,getPutOther,getPutSame,memGet,b.mask,b.tab,b.lim,b.num,b.mul]

end Lantern.ARM64.SeenIndex
