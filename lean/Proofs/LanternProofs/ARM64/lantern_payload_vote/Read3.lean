import LanternProofs.ARM64.lantern_payload_vote.Count2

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

def read3Trace (e : Env) (a : Args) :=
  [readEvent e 90 (a.view+112),
   readEvent e 91 (a.view+32),
   quietEvent e 92,
   readEvent e 93 (a.view+104),
   quietEvent e 94]

theorem doRead3 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s90 : State}
    (p90 : At e s90 90)
    (hi : get s90 10 = accumulate m a 3) :
    ∃ t, At e t 95 ∧
      get t 12 = matching m a 3 ∧
      get t 10 = accumulate m a 3 ∧
      Fragment e s90 t (read3Trace e a) := by
  let s91 := (put s90 12 (addr (u64At m (a.view+112)))).advancePC
  have p91 : At e s91 91 := (p90.write (d := 12) (by decide) _).next
  have w90 := readWordStep (i := ⟨90,by decide⟩) ha p90 (reg := 12) (off := 112) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s92 := (put s91 13 (addr (u64At m (a.view+32)))).advancePC
  have p92 : At e s92 92 := (p91.write (d := 13) (by decide) _).next
  have w91 := readWordStep (i := ⟨91,by decide⟩) ha p91 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s93 := (put s92 12 (get s92 12 ^^^ get s92 13)).advancePC
  have p93 : At e s93 93 := (p92.write (d := 12) (by decide) _).next
  have w92 := quietStep (i := ⟨92,by decide⟩) ha p92.frame p92.pc rfl rfl
    (show eval a.preset e.prog 92 s92 = s93 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s94 := (put s93 13 (addr (u64At m (a.view+104)))).advancePC
  have p94 : At e s94 94 := (p93.write (d := 13) (by decide) _).next
  have w93 := readWordStep (i := ⟨93,by decide⟩) ha p93 (reg := 13) (off := 104) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s95 := (put s94 12 (get s94 12 &&& get s94 13)).advancePC
  have p95 : At e s95 95 := (p94.write (d := 12) (by decide) _).next
  have w94 := quietStep (i := ⟨94,by decide⟩) ha p94.frame p94.pc rfl rfl
    (show eval a.preset e.prog 94 s94 = s95 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w90 w91) w92) w93) w94)
  refine ⟨s95,p95,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s91,s92,s93,s94,s95,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s91,s92,s93,s94,s95,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
