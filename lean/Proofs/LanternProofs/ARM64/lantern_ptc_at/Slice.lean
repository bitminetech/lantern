import LanternProofs.ARM64.lantern_ptc_at.Steps

namespace Lantern.Proofs.ARM64.lantern_ptc_at

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def sliceTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   readEvent e 1 (a.view+8),
   readEvent e 2 (a.view+16),
   readEvent e 3 (a.view+24),
   quietEvent e 4,
   quietEvent e 5,
   quietEvent e 6,
   quietEvent e 7]

theorem doSlice {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 8 ∧
      get t 14 = ((addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) <<< amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t 15 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t 10 = addr (forkEpoch m a) ∧
      get t 12 = addr (requested m a) ∧
      get t 11 = addr (requested m a) ∧
      get t 13 = addr (Lantern.Reference.PtcAt.shift m a) ∧
      Fragment e e.state t (sliceTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 14 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 14) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 14) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 12 (addr (u64At m (a.view+8)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 12) (by decide) _).next
  have w1 := readWordStep (i := ⟨1,by decide⟩) ha p1 (reg := 12) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s3 := (put s2 10 (addr (u64At m (a.view+16)))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 10) (by decide) _).next
  have w2 := readWordStep (i := ⟨2,by decide⟩) ha p2 (reg := 10) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s4 := (put s3 13 (addr (u64At m (a.view+24)))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 13) (by decide) _).next
  have w3 := readWordStep (i := ⟨3,by decide⟩) ha p3 (reg := 13) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s5 := (put s4 14 (get s4 14 >>> ((get s4 13).toNat % 64))).advancePC
  have p5 : At e s5 5 := (p4.write (d := 14) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from rfl) ⟨rfl,rfl⟩
  let s6 := (put s5 15 (get s5 14)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 15) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from regCopy _ _ 15 14) ⟨rfl,rfl⟩
  let s7 := (put s6 14 (get s6 14 <<< ((get s6 13).toNat % 64))).advancePC
  have p7 : At e s7 7 := (p6.write (d := 14) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from rfl) ⟨rfl,rfl⟩
  let s8 := (put s7 11 (get s7 12)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 11) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval a.preset e.prog 7 s7 = s8 from regCopy _ _ 11 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7)
  refine ⟨s8,p8,?_,?_,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8] <;> rfl

end Lantern.Proofs.ARM64.lantern_ptc_at
