import LanternProofs.ARM64.SeenIndex.Prepare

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

def wipeLog (e : Env) (l : Layout) (i : Nat) :=
  [indexLog e 6 (l.cell i),quiet e 7,quiet e 8]

theorem wipe (hv : Valid l a) (ha : admitted e m a) (hi : i < l.slots) {s6 : State}
    (b : Clear e a l i s6 6) (c : Cleared m l s6.mem.read8 0 i) :
    ∃ u, Clear e a l (i+1) u 4 ∧ Cleared m l u.mem.read8 0 (i+1) ∧ Path e s6 u (wipeLog e l i) := by
  obtain ⟨f6,H7,w⟩ := store6 (v := 0) hv ha hi b.live (by rw [b.tab,b.num,cell_eq]) (by decide) rfl
  let s7 := (s6.setMem (s6.mem.write32 (addr (l.cell i)) ((addr 0).setWidth 32))).advancePC
  change At e a s7 7 at H7
  let s8 := (put s7 3 (addr (i+1))).advancePC
  have f7 : Fragment e s7 s8 (quiet e 7) := by
    apply one (op := immOp .ADD 3 3 1) ha.1 (op _ ⟨7,by decide⟩) H7.code H7.run H7.pc rfl rfl
    · rw [stepPtr,show get s7 3 = addr i from b.num];unfold s8 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩
  have H8 : At e a s8 8 := H7.putNext _ _ (by decide)
  let t := s8.setPC (pcAt e 4)
  have f8 : Fragment e s8 t (quiet e 8) := by
    apply one (op := .b (-16)) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
    · exact congrArg s8.setPC (pcForward H8.pc (-16) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩

  refine ⟨t,⟨H8.jump 4,?_,?_,?_,?_⟩,c.up hv hi w,fun _ _ walk => f6 _ _ (f7 _ _ (f8 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [t,s8,s7,regPC,getNext,getPutOther,getPutSame,memGet,b.seen,b.lim,b.tab]

end Lantern.ARM64.SeenIndex
