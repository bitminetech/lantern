import LanternProofs.ARM64.lantern_validator_room.Steps

namespace Lantern.Proofs.ARM64.lantern_validator_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def validatorsTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   readEvent e 1 (a.view+16),
   quietEvent e 2,
   quietEvent e 3,
   readEvent e 4 (a.view+8),
   quietEvent e 5,
   quietEvent e 6]

theorem doValidators {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 7 ∧
      get t 10 = test1 m a ∧
      Fragment e e.state t (validatorsTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 13 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 13) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 13) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 12 (addr (u64At m (a.view+16)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 12) (by decide) _).next
  have w1 := readWordStep (i := ⟨1,by decide⟩) ha p1 (reg := 12) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s3 := (put s2 12 (get s2 12 - get s2 13)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from subRegStep ..) ⟨rfl,rfl⟩
  let s4 := (put s3 12 (get s3 12 >>> 7)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 12) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval a.preset e.prog 3 s3 = s4 from rfl) ⟨rfl,rfl⟩
  let s5 := (put s4 13 (addr (u64At m (a.view+8)))).advancePC
  have p5 : At e s5 5 := (p4.write (d := 13) (by decide) _).next
  have w4 := readWordStep (i := ⟨4,by decide⟩) ha p4 (reg := 13) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s6 := (put s5 12 (get s5 12 - get s5 13)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 12) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from subRegStep ..) ⟨rfl,rfl⟩
  let s7 := (put s6 10 (get s6 12)).advancePC
  have p7 : At e s7 7 := (p6.write (d := 10) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from regCopy _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6)
  refine ⟨s7,p7,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,test1,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.ARM64.lantern_validator_room
