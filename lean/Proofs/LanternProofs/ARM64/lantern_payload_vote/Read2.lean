import LanternProofs.ARM64.lantern_payload_vote.Count1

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

def read2Trace (e : Env) (a : Args) :=
  [readEvent e 60 (a.view+96),
   readEvent e 61 (a.view+32),
   quietEvent e 62,
   readEvent e 63 (a.view+88),
   quietEvent e 64]

theorem doRead2 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s60 : State}
    (p60 : At e s60 60)
    (hi : get s60 10 = accumulate m a 2) :
    ∃ t, At e t 65 ∧
      get t 12 = matching m a 2 ∧
      get t 10 = accumulate m a 2 ∧
      Fragment e s60 t (read2Trace e a) := by
  let s61 := (put s60 12 (addr (u64At m (a.view+96)))).advancePC
  have p61 : At e s61 61 := (p60.write (d := 12) (by decide) _).next
  have w60 := readWordStep (i := ⟨60,by decide⟩) ha p60 (reg := 12) (off := 96) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s62 := (put s61 13 (addr (u64At m (a.view+32)))).advancePC
  have p62 : At e s62 62 := (p61.write (d := 13) (by decide) _).next
  have w61 := readWordStep (i := ⟨61,by decide⟩) ha p61 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s63 := (put s62 12 (get s62 12 ^^^ get s62 13)).advancePC
  have p63 : At e s63 63 := (p62.write (d := 12) (by decide) _).next
  have w62 := quietStep (i := ⟨62,by decide⟩) ha p62.frame p62.pc rfl rfl
    (show eval a.preset e.prog 62 s62 = s63 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s64 := (put s63 13 (addr (u64At m (a.view+88)))).advancePC
  have p64 : At e s64 64 := (p63.write (d := 13) (by decide) _).next
  have w63 := readWordStep (i := ⟨63,by decide⟩) ha p63 (reg := 13) (off := 88) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s65 := (put s64 12 (get s64 12 &&& get s64 13)).advancePC
  have p65 : At e s65 65 := (p64.write (d := 12) (by decide) _).next
  have w64 := quietStep (i := ⟨64,by decide⟩) ha p64.frame p64.pc rfl rfl
    (show eval a.preset e.prog 64 s64 = s65 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w60 w61) w62) w63) w64)
  refine ⟨s65,p65,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s61,s62,s63,s64,s65,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s61,s62,s63,s64,s65,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
