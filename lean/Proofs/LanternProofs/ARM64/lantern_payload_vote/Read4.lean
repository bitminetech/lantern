import LanternProofs.ARM64.lantern_payload_vote.Count3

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

def read4Trace (e : Env) (a : Args) :=
  [readEvent e 120 (a.view+128),
   readEvent e 121 (a.view+32),
   quietEvent e 122,
   readEvent e 123 (a.view+120),
   quietEvent e 124]

theorem doRead4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s120 : State}
    (p120 : At e s120 120)
    (hi : get s120 10 = accumulate m a 4) :
    ∃ t, At e t 125 ∧
      get t 12 = matching m a 4 ∧
      get t 10 = accumulate m a 4 ∧
      Fragment e s120 t (read4Trace e a) := by
  let s121 := (put s120 12 (addr (u64At m (a.view+128)))).advancePC
  have p121 : At e s121 121 := (p120.write (d := 12) (by decide) _).next
  have w120 := readWordStep (i := ⟨120,by decide⟩) ha p120 (reg := 12) (off := 128) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s122 := (put s121 13 (addr (u64At m (a.view+32)))).advancePC
  have p122 : At e s122 122 := (p121.write (d := 13) (by decide) _).next
  have w121 := readWordStep (i := ⟨121,by decide⟩) ha p121 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s123 := (put s122 12 (get s122 12 ^^^ get s122 13)).advancePC
  have p123 : At e s123 123 := (p122.write (d := 12) (by decide) _).next
  have w122 := quietStep (i := ⟨122,by decide⟩) ha p122.frame p122.pc rfl rfl
    (show eval a.preset e.prog 122 s122 = s123 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s124 := (put s123 13 (addr (u64At m (a.view+120)))).advancePC
  have p124 : At e s124 124 := (p123.write (d := 13) (by decide) _).next
  have w123 := readWordStep (i := ⟨123,by decide⟩) ha p123 (reg := 13) (off := 120) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s125 := (put s124 12 (get s124 12 &&& get s124 13)).advancePC
  have p125 : At e s125 125 := (p124.write (d := 12) (by decide) _).next
  have w124 := quietStep (i := ⟨124,by decide⟩) ha p124.frame p124.pc rfl rfl
    (show eval a.preset e.prog 124 s124 = s125 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w120 w121) w122) w123) w124)
  refine ⟨s125,p125,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s121,s122,s123,s124,s125,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s121,s122,s123,s124,s125,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
