import LanternProofs.ARM64.lantern_payload_vote.Steps

namespace Lantern.Proofs.ARM64.lantern_payload_vote

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def read0Trace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+64),
   readEvent e 1 (a.view+32),
   quietEvent e 2,
   readEvent e 3 (a.view+56),
   quietEvent e 4]

theorem doRead0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 5 ∧
      get t 12 = matching m a 0 ∧
      Fragment e e.state t (read0Trace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 12 (addr (u64At m (a.view+64)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 12) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 12) (off := 64) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 13 (addr (u64At m (a.view+32)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 13) (by decide) _).next
  have w1 := readWordStep (i := ⟨1,by decide⟩) ha p1 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s3 := (put s2 12 (get s2 12 ^^^ get s2 13)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s4 := (put s3 13 (addr (u64At m (a.view+56)))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 13) (by decide) _).next
  have w3 := readWordStep (i := ⟨3,by decide⟩) ha p3 (reg := 13) (off := 56) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s5 := (put s4 12 (get s4 12 &&& get s4 13)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 12) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4)
  refine ⟨s5,p5,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
