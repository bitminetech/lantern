import LanternProofs.ARM64.SeenFindKey.Words

namespace Lantern.ARM64.SeenFindKey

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


def advanceLog (e : Env) := [quiet e 37,quiet e 38]

theorem advance (ha : admitted e m a) {s37 : State} (b : Row e m a (slot m a h) s37 37) :
    ∃ u, Row e m a (SeenProbe.next m a h) u 17 ∧ Path e s37 u (advanceLog e) := by
  have H37 := b.atPC
  let s38 := (put s37 5 (SeenProbe.next m a h)).advancePC
  have f37 : Fragment e s37 s38 (quiet e 37) := by
    apply one (op := immOp .ADD 5 5 1) ha.1 (op _ ⟨37,by decide⟩) H37.code H37.run H37.pc rfl rfl
    · rw [stepPtr,b.ix];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩
  have H38 : At e a s38 38 := H37.putNext _ _ (by decide)

  let u := s38.setPC (pcAt e 17)
  have f38 : Fragment e s38 u (quiet e 38) := by
    apply one (op := .b (-84)) ha.1 (op _ ⟨38,by decide⟩) H38.code H38.run H38.pc rfl rfl
    · exact congrArg s38.setPC (pcForward H38.pc (-84) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩
  refine ⟨u,⟨H38.jump 17,b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ _ walk => f37 _ _ (f38 _ _ walk)⟩
  all_goals simp (config := {decide := true}) only [u,s38,regPC,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.out,b.mask,b.table]

def publishLog (e : Env) (a : Args) := [writeLog e 42 a.out,quiet e 43,quiet e 44]
def emptyLog (e : Env) (a : Args) := quiet e 39 :: quiet e 40 :: publishLog e a
def foundLog (e : Env) (a : Args) := quiet e 41 :: publishLog e a

theorem emitResult (he : Entry .find m a) (ha : admitted e m a) (H : At e a s 42)
    (mem : s.mem.read8 = m) (out : get s 2 = addr a.out)
    (value : get s 3 = addr v) (bound : v < 2^64) (eq : lookup m a = v) :
    Runs e m a s (publishLog e a) := by
  obtain ⟨f,loaded,w⟩ := emit ha H.code H.run H.sp 42 (r 3) 2 0 a.out v H.pc (op _ ⟨42,by decide⟩)
    (by rw [out,show addr 0 = 0#64 from rfl,BitVec.add_zero]) value bound (he.output rfl).1 H.write (fun _ => id)
  let c := (s.setMem (s.mem.write64 (addr a.out) (addr v))).advancePC
  have hc : c.pc = pcAt e 43 := advancePcAt (s := s.setMem _) H.pc
  have post : Post .find m a 0 c.mem.read8 := by
    rw [mem] at w
    exact ⟨⟨rfl,show HoldsU64 _ _ _ from eq.symm ▸ w.holds⟩,w.frame⟩
  obtain ⟨z,walk,ret,ok⟩ := finish (c := c) (k := 43) ha H.run hc loaded H.sp H.fp H.saved 0 (op _ ⟨43,by decide⟩)
    (op _ ⟨44,by decide⟩) post
  exact ⟨z,f _ _ walk,ret,ok⟩

theorem emptyRun (he : Entry .find m a) (ha : admitted e m a) {s39 : State}
    (b : Row e m a h s39 39) (eq : lookup m a = 0) :
    Runs e m a s39 (emptyLog e a) := by
  have H39 := b.atPC
  let s40 := (put s39 3 (addr 0)).advancePC
  have f39 : Fragment e s39 s40 (quiet e 39) := by
    apply one (op := movZ 3 0) ha.1 (op _ ⟨39,by decide⟩) H39.code H39.run H39.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩
  have H40 : At e a s40 40 := H39.putNext _ _ (by decide)

  let s42 := s40.setPC (pcAt e 42)
  have f40 : Fragment e s40 s42 (quiet e 40) := by
    apply one (op := .b 8) ha.1 (op _ ⟨40,by decide⟩) H40.code H40.run H40.pc rfl rfl
    · exact congrArg s40.setPC (pcForward H40.pc 8 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩
  have H42 : At e a s42 42 := H40.jump 42
  obtain ⟨z,walk,ret,ok⟩ := emitResult he ha H42 b.mem
    (by simp (config := {decide := true}) only [s42,s40,b.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]) (by simp (config := {decide := true}) only [s42,s40,getNext,getPutOther,getPutSame,getPS,memGet,regPC]) (by decide) eq
  exact ⟨z,f39 _ _ (f40 _ _ walk),ret,ok⟩

theorem foundRun (he : Entry .find m a) (ha : admitted e m a) {s41 : State}
    (b : Row e m a h s41 41) (eq : lookup m a = 1) :
    Runs e m a s41 (foundLog e a) := by
  have H41 := b.atPC
  let s42 := (put s41 3 (addr 1)).advancePC
  have f41 : Fragment e s41 s42 (quiet e 41) := by
    apply one (op := movZ 3 1) ha.1 (op _ ⟨41,by decide⟩) H41.code H41.run H41.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩
  have H42 : At e a s42 42 := H41.putNext _ _ (by decide)
  obtain ⟨z,walk,ret,ok⟩ := emitResult he ha H42 b.mem
    (by simp (config := {decide := true}) only [s42,b.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]) (by simp (config := {decide := true}) only [s42,getNext,getPutOther,getPutSame,getPS,memGet,regPC]) (by decide) eq
  exact ⟨z,f41 _ _ (walk),ret,ok⟩

end Lantern.ARM64.SeenFindKey
