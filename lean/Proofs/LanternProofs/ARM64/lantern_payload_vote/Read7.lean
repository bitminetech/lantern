import LanternProofs.ARM64.lantern_payload_vote.Count6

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

def read7Trace (e : Env) (a : Args) :=
  [readEvent e 210 (a.view+176),
   readEvent e 211 (a.view+32),
   quietEvent e 212,
   readEvent e 213 (a.view+168),
   quietEvent e 214]

theorem doRead7 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s210 : State}
    (p210 : At e s210 210)
    (hi : get s210 10 = accumulate m a 7) :
    ∃ t, At e t 215 ∧
      get t 12 = matching m a 7 ∧
      get t 10 = accumulate m a 7 ∧
      Fragment e s210 t (read7Trace e a) := by
  let s211 := (put s210 12 (addr (u64At m (a.view+176)))).advancePC
  have p211 : At e s211 211 := (p210.write (d := 12) (by decide) _).next
  have w210 := readWordStep (i := ⟨210,by decide⟩) ha p210 (reg := 12) (off := 176) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s212 := (put s211 13 (addr (u64At m (a.view+32)))).advancePC
  have p212 : At e s212 212 := (p211.write (d := 13) (by decide) _).next
  have w211 := readWordStep (i := ⟨211,by decide⟩) ha p211 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s213 := (put s212 12 (get s212 12 ^^^ get s212 13)).advancePC
  have p213 : At e s213 213 := (p212.write (d := 12) (by decide) _).next
  have w212 := quietStep (i := ⟨212,by decide⟩) ha p212.frame p212.pc rfl rfl
    (show eval a.preset e.prog 212 s212 = s213 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s214 := (put s213 13 (addr (u64At m (a.view+168)))).advancePC
  have p214 : At e s214 214 := (p213.write (d := 13) (by decide) _).next
  have w213 := readWordStep (i := ⟨213,by decide⟩) ha p213 (reg := 13) (off := 168) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s215 := (put s214 12 (get s214 12 &&& get s214 13)).advancePC
  have p215 : At e s215 215 := (p214.write (d := 12) (by decide) _).next
  have w214 := quietStep (i := ⟨214,by decide⟩) ha p214.frame p214.pc rfl rfl
    (show eval a.preset e.prog 214 s214 = s215 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w210 w211) w212) w213) w214)
  refine ⟨s215,p215,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s211,s212,s213,s214,s215,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s211,s212,s213,s214,s215,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
