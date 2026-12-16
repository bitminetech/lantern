import LanternProofs.ARM64.SeenSuperset.Byte

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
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


def advanceLog (e : Env) := [quiet e 49,quiet e 50,quiet e 51]

theorem advance (ha : admitted e m a) (hi : i < count m a) {s49 : State} (b : Row e m a i s49 49) :
    ∃ u, Row e m a (i+1) u 3 ∧ Path e s49 u (advanceLog e) := by
  have H49 := b.atPC
  let s50 := (put s49 7 (addr (row m a (i+1)))).advancePC
  have f49 : Fragment e s49 s50 (quiet e 49) := by
    apply one (op := immOp .ADD 7 7 320) ha.1 (op _ ⟨49,by decide⟩) H49.code H49.run H49.pc rfl rfl
    · unfold s50
      rw [stepPtr,b.ptr,show row m a (i+1) = row m a i + 320 by unfold row;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩
  have H50 : At e a s50 50 := H49.putNext _ _ (by decide)
  let s51 := (put s50 8 (addr (count m a - (i+1)))).advancePC
  have f50 : Fragment e s50 s51 (quiet e 50) := by
    apply one (op := immOp .SUB 8 8 (1#12)) ha.1 (op _ ⟨50,by decide⟩) H50.code H50.run H50.pc rfl rfl
    · rw [subStep _ _ _ 1 (by decide),show get s50 8 = addr (count m a-i) by
        simp (config := {decide := true}) only [s50,getNext,getPutOther,b.rem]]
      rw [show count m a-i = count m a-(i+1)+1 by omega]
      unfold s51 addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    · exact Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩
  have H51 : At e a s51 51 := H50.putNext _ _ (by decide)
  let u := s51.setPC (pcAt e 3)
  have f51 : Fragment e s51 u (quiet e 51) := by
    apply one (op := .b (-192)) ha.1 (op _ ⟨51,by decide⟩) H51.code H51.run H51.pc rfl rfl
    · exact congrArg s51.setPC (pcForward H51.pc (-192) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩
  refine ⟨u,⟨H51.jump 3,b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ _ walk => f49 _ _ (f50 _ _ (f51 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [u,s51,s50,regPC,getNext,getPutOther,getPutSame,
    b.sel,b.root,b.bits,b.out]

theorem nextByte (ha : admitted e m a) {s47 : State} (b : Row e m a i s47 47)
    (lim : get s47 9 = addr (span a)) (num : get s47 10 = addr j) :
    ∃ u, ByteRow e m a i (j+1) u 40 ∧ Path e s47 u [quiet e 47,quiet e 48] := by
  have H47 := b.atPC
  let s48 := (put s47 10 (addr (j+1))).advancePC
  have f47 : Fragment e s47 s48 (quiet e 47) := by
    apply one (op := immOp .ADD 10 10 1) ha.1 (op _ ⟨47,by decide⟩) H47.code H47.run H47.pc rfl rfl
    · rw [stepPtr,num];unfold s48 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩
  have H48 : At e a s48 48 := H47.putNext _ _ (by decide)
  let u := s48.setPC (pcAt e 40)
  have f48 : Fragment e s48 u (quiet e 48) := by
    apply one (op := .b (-32)) ha.1 (op _ ⟨48,by decide⟩) H48.code H48.run H48.pc rfl rfl
    · exact congrArg s48.setPC (pcForward H48.pc (-32) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩
  refine ⟨u,⟨⟨H48.jump 40,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,fun _ _ walk => f47 _ _ (f48 _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [u,s48,regPC,getNext,getPutOther,getPutSame,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out,lim]

end Lantern.ARM64.SeenSuperset
