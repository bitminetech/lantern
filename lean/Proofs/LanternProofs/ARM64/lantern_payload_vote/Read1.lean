import LanternProofs.ARM64.lantern_payload_vote.Count0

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

def read1Trace (e : Env) (a : Args) :=
  [readEvent e 30 (a.view+80),
   readEvent e 31 (a.view+32),
   quietEvent e 32,
   readEvent e 33 (a.view+72),
   quietEvent e 34]

theorem doRead1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s30 : State}
    (p30 : At e s30 30)
    (hi : get s30 10 = accumulate m a 1) :
    ∃ t, At e t 35 ∧
      get t 12 = matching m a 1 ∧
      get t 10 = accumulate m a 1 ∧
      Fragment e s30 t (read1Trace e a) := by
  let s31 := (put s30 12 (addr (u64At m (a.view+80)))).advancePC
  have p31 : At e s31 31 := (p30.write (d := 12) (by decide) _).next
  have w30 := readWordStep (i := ⟨30,by decide⟩) ha p30 (reg := 12) (off := 80) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s32 := (put s31 13 (addr (u64At m (a.view+32)))).advancePC
  have p32 : At e s32 32 := (p31.write (d := 13) (by decide) _).next
  have w31 := readWordStep (i := ⟨31,by decide⟩) ha p31 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s33 := (put s32 12 (get s32 12 ^^^ get s32 13)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 12) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s34 := (put s33 13 (addr (u64At m (a.view+72)))).advancePC
  have p34 : At e s34 34 := (p33.write (d := 13) (by decide) _).next
  have w33 := readWordStep (i := ⟨33,by decide⟩) ha p33 (reg := 13) (off := 72) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s35 := (put s34 12 (get s34 12 &&& get s34 13)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 12) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w30 w31) w32) w33) w34)
  refine ⟨s35,p35,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s31,s32,s33,s34,s35,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s31,s32,s33,s34,s35,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
