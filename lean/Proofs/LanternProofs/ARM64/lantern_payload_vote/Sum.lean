import LanternProofs.ARM64.lantern_payload_vote.Count7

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

def sumTrace (e : Env) (_a : Args) :=
  [quietEvent e 240,
   quietEvent e 241,
   quietEvent e 242,
   quietEvent e 243,
   quietEvent e 244,
   quietEvent e 245,
   quietEvent e 246,
   quietEvent e 247]

theorem doSum {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s240 : State}
    (p240 : At e s240 240)
    (hi : get s240 10 = accumulate m a 8) :
    ∃ t, At e t 248 ∧
      get t 10 = collapse (accumulate m a 8) ∧
      Fragment e s240 t (sumTrace e a) := by
  let s241 := (put s240 12 (get s240 10)).advancePC
  have p241 : At e s241 241 := (p240.write (d := 12) (by decide) _).next
  have w240 := quietStep (i := ⟨240,by decide⟩) ha p240.frame p240.pc rfl rfl
    (show eval a.preset e.prog 240 s240 = s241 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s242 := (put s241 12 (get s241 12 >>> 32)).advancePC
  have p242 : At e s242 242 := (p241.write (d := 12) (by decide) _).next
  have w241 := quietStep (i := ⟨241,by decide⟩) ha p241.frame p241.pc rfl rfl
    (show eval a.preset e.prog 241 s241 = s242 from rfl) ⟨rfl,rfl⟩
  let s243 := (put s242 10 (get s242 10 + get s242 12)).advancePC
  have p243 : At e s243 243 := (p242.write (d := 10) (by decide) _).next
  have w242 := quietStep (i := ⟨242,by decide⟩) ha p242.frame p242.pc rfl rfl
    (show eval a.preset e.prog 242 s242 = s243 from addRegStep ..) ⟨rfl,rfl⟩
  let s244 := (put s243 12 (get s243 10)).advancePC
  have p244 : At e s244 244 := (p243.write (d := 12) (by decide) _).next
  have w243 := quietStep (i := ⟨243,by decide⟩) ha p243.frame p243.pc rfl rfl
    (show eval a.preset e.prog 243 s243 = s244 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s245 := (put s244 12 (get s244 12 >>> 16)).advancePC
  have p245 : At e s245 245 := (p244.write (d := 12) (by decide) _).next
  have w244 := quietStep (i := ⟨244,by decide⟩) ha p244.frame p244.pc rfl rfl
    (show eval a.preset e.prog 244 s244 = s245 from rfl) ⟨rfl,rfl⟩
  let s246 := (put s245 10 (get s245 10 + get s245 12)).advancePC
  have p246 : At e s246 246 := (p245.write (d := 10) (by decide) _).next
  have w245 := quietStep (i := ⟨245,by decide⟩) ha p245.frame p245.pc rfl rfl
    (show eval a.preset e.prog 245 s245 = s246 from addRegStep ..) ⟨rfl,rfl⟩
  let s247 := (put s246 10 (get s246 10 <<< 48)).advancePC
  have p247 : At e s247 247 := (p246.write (d := 10) (by decide) _).next
  have w246 := quietStep (i := ⟨246,by decide⟩) ha p246.frame p246.pc rfl rfl
    (show eval a.preset e.prog 246 s246 = s247 from rfl) ⟨rfl,rfl⟩
  let s248 := (put s247 10 (get s247 10 >>> 48)).advancePC
  have p248 : At e s248 248 := (p247.write (d := 10) (by decide) _).next
  have w247 := quietStep (i := ⟨247,by decide⟩) ha p247.frame p247.pc rfl rfl
    (show eval a.preset e.prog 247 s247 = s248 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w240 w241) w242) w243) w244) w245) w246) w247)
  refine ⟨s248,p248,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s241,s242,s243,s244,s245,s246,s247,s248,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,collapse] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
