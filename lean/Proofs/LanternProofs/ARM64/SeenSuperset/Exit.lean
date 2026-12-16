import LanternProofs.ARM64.SeenSuperset.Advance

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


def emptyLog (e : Env) (a : Args) := [writeLog e 52 a.out,quiet e 53,quiet e 54]

theorem emptyRun (he : Entry m a) (ha : admitted e m a) {s52 : State}
    (b : Row e m a i s52 52) (eq : ref m a = 0) :
    Runs e m a s52 (emptyLog e a) := by
  have H52 := b.atPC
  have out : get s52 4 = addr a.out := by exact b.out
  have value : s52.readReg64 .xzr = addr 0 := by
    rfl
  obtain ⟨f,loaded,w⟩ := emit ha H52.code H52.run H52.sp 52 .xzr 4 0 a.out 0 H52.pc (op _ ⟨52,by decide⟩)
    (by rw [out,show addr 0 = 0#64 from rfl,BitVec.add_zero]) value (by decide) he.outFit H52.write (fun _ => id)
  let c := (s52.setMem (s52.mem.write64 (addr a.out) (addr 0))).advancePC
  have hc : c.pc = pcAt e 53 := advancePcAt (s := s52.setMem _) H52.pc
  have post : Post m a 0 c.mem.read8 := by
    have mem : s52.mem.read8 = m := b.mem
    rw [mem] at w
    refine ⟨⟨rfl,?_⟩,w.frame⟩
    rw [eq];exact w.holds
  obtain ⟨z,walk,ret,ok⟩ := finish (c := c) (k := 53) ha H52.run hc loaded H52.sp H52.fp H52.saved 0 (op _ ⟨53,by decide⟩)
    (op _ ⟨54,by decide⟩) post
  exact ⟨z,f _ _ walk,ret,ok⟩

def foundLog (e : Env) (a : Args) := [quiet e 55,writeLog e 56 a.out,quiet e 57,quiet e 58]

theorem foundRun (he : Entry m a) (ha : admitted e m a) {s55 : State}
    (b : Row e m a i s55 55) (eq : ref m a = 1) :
    Runs e m a s55 (foundLog e a) := by
  have H55 := b.atPC
  let s56 := (put s55 10 (addr 1)).advancePC
  have f55 : Fragment e s55 s56 (quiet e 55) := by
    apply one (op := movZ 10 1) ha.1 (op _ ⟨55,by decide⟩) H55.code H55.run H55.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩
  have H56 : At e a s56 56 := H55.putNext _ _ (by decide)
  have out : get s56 4 = addr a.out := by simp (config := {decide := true}) only [s56,getNext,getPutOther,b.out]
  have value : s56.readReg64 (r 10) = addr 1 := by
    change get s56 10 = _;simp (config := {decide := true}) only [s56,getNext,getPutSame]
  obtain ⟨f,loaded,w⟩ := emit ha H56.code H56.run H56.sp 56 (r 10) 4 0 a.out 1 H56.pc (op _ ⟨56,by decide⟩)
    (by rw [out,show addr 0 = 0#64 from rfl,BitVec.add_zero]) value (by decide) he.outFit H56.write (fun _ => id)
  let c := (s56.setMem (s56.mem.write64 (addr a.out) (addr 1))).advancePC
  have hc : c.pc = pcAt e 57 := advancePcAt (s := s56.setMem _) H56.pc
  have post : Post m a 0 c.mem.read8 := by
    have mem : s56.mem.read8 = m := b.mem
    rw [mem] at w
    refine ⟨⟨rfl,?_⟩,w.frame⟩
    rw [eq];exact w.holds
  obtain ⟨z,walk,ret,ok⟩ := finish (c := c) (k := 57) ha H56.run hc loaded H56.sp H56.fp H56.saved 0 (op _ ⟨57,by decide⟩)
    (op _ ⟨58,by decide⟩) post
  exact ⟨z,f55 _ _ (f _ _ walk),ret,ok⟩

end Lantern.ARM64.SeenSuperset
