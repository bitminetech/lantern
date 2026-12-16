import LanternProofs.ARM64.SeenAddKey.Probe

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


def advanceLog (e : Env) := [quiet e 17,quiet e 18]

theorem advance (ha : admitted e m a) {s17 : State} (b : Row e m a (slot m a h) s17 17) :
    ∃ u, Row e m a (SeenProbe.next m a h) u 14 ∧ Path e s17 u (advanceLog e) := by
  have H17 := b.atPC
  let s18 := (put s17 5 (SeenProbe.next m a h)).advancePC
  have f17 : Fragment e s17 s18 (quiet e 17) := by
    apply one (op := immOp .ADD 5 5 1) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · rw [stepPtr,b.ix];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩
  have H18 : At e a s18 18 := H17.putNext _ _ (by decide)

  let u := s18.setPC (pcAt e 14)
  have f18 : Fragment e s18 u (quiet e 18) := by
    apply one (op := .b (-16)) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · exact congrArg s18.setPC (pcForward H18.pc (-16) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩
  refine ⟨u,⟨H18.jump 14,b.mem,?_,?_,?_,?_,?_⟩,fun _ _ walk => f17 _ _ (f18 _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [u,s18,regPC,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.mask,b.table]

end Lantern.ARM64.SeenAddKey
