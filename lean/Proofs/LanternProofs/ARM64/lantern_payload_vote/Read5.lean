import LanternProofs.ARM64.lantern_payload_vote.Count4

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

def read5Trace (e : Env) (a : Args) :=
  [readEvent e 150 (a.view+144),
   readEvent e 151 (a.view+32),
   quietEvent e 152,
   readEvent e 153 (a.view+136),
   quietEvent e 154]

theorem doRead5 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s150 : State}
    (p150 : At e s150 150)
    (hi : get s150 10 = accumulate m a 5) :
    ∃ t, At e t 155 ∧
      get t 12 = matching m a 5 ∧
      get t 10 = accumulate m a 5 ∧
      Fragment e s150 t (read5Trace e a) := by
  let s151 := (put s150 12 (addr (u64At m (a.view+144)))).advancePC
  have p151 : At e s151 151 := (p150.write (d := 12) (by decide) _).next
  have w150 := readWordStep (i := ⟨150,by decide⟩) ha p150 (reg := 12) (off := 144) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s152 := (put s151 13 (addr (u64At m (a.view+32)))).advancePC
  have p152 : At e s152 152 := (p151.write (d := 13) (by decide) _).next
  have w151 := readWordStep (i := ⟨151,by decide⟩) ha p151 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s153 := (put s152 12 (get s152 12 ^^^ get s152 13)).advancePC
  have p153 : At e s153 153 := (p152.write (d := 12) (by decide) _).next
  have w152 := quietStep (i := ⟨152,by decide⟩) ha p152.frame p152.pc rfl rfl
    (show eval a.preset e.prog 152 s152 = s153 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s154 := (put s153 13 (addr (u64At m (a.view+136)))).advancePC
  have p154 : At e s154 154 := (p153.write (d := 13) (by decide) _).next
  have w153 := readWordStep (i := ⟨153,by decide⟩) ha p153 (reg := 13) (off := 136) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s155 := (put s154 12 (get s154 12 &&& get s154 13)).advancePC
  have p155 : At e s155 155 := (p154.write (d := 12) (by decide) _).next
  have w154 := quietStep (i := ⟨154,by decide⟩) ha p154.frame p154.pc rfl rfl
    (show eval a.preset e.prog 154 s154 = s155 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w150 w151) w152) w153) w154)
  refine ⟨s155,p155,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s151,s152,s153,s154,s155,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s151,s152,s153,s154,s155,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
