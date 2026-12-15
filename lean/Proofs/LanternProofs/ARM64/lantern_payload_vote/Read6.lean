import LanternProofs.ARM64.lantern_payload_vote.Count5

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

def read6Trace (e : Env) (a : Args) :=
  [readEvent e 180 (a.view+160),
   readEvent e 181 (a.view+32),
   quietEvent e 182,
   readEvent e 183 (a.view+152),
   quietEvent e 184]

theorem doRead6 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s180 : State}
    (p180 : At e s180 180)
    (hi : get s180 10 = accumulate m a 6) :
    ∃ t, At e t 185 ∧
      get t 12 = matching m a 6 ∧
      get t 10 = accumulate m a 6 ∧
      Fragment e s180 t (read6Trace e a) := by
  let s181 := (put s180 12 (addr (u64At m (a.view+160)))).advancePC
  have p181 : At e s181 181 := (p180.write (d := 12) (by decide) _).next
  have w180 := readWordStep (i := ⟨180,by decide⟩) ha p180 (reg := 12) (off := 160) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s182 := (put s181 13 (addr (u64At m (a.view+32)))).advancePC
  have p182 : At e s182 182 := (p181.write (d := 13) (by decide) _).next
  have w181 := readWordStep (i := ⟨181,by decide⟩) ha p181 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s183 := (put s182 12 (get s182 12 ^^^ get s182 13)).advancePC
  have p183 : At e s183 183 := (p182.write (d := 12) (by decide) _).next
  have w182 := quietStep (i := ⟨182,by decide⟩) ha p182.frame p182.pc rfl rfl
    (show eval a.preset e.prog 182 s182 = s183 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s184 := (put s183 13 (addr (u64At m (a.view+152)))).advancePC
  have p184 : At e s184 184 := (p183.write (d := 13) (by decide) _).next
  have w183 := readWordStep (i := ⟨183,by decide⟩) ha p183 (reg := 13) (off := 152) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s185 := (put s184 12 (get s184 12 &&& get s184 13)).advancePC
  have p185 : At e s185 185 := (p184.write (d := 12) (by decide) _).next
  have w184 := quietStep (i := ⟨184,by decide⟩) ha p184.frame p184.pc rfl rfl
    (show eval a.preset e.prog 184 s184 = s185 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w180 w181) w182) w183) w184)
  refine ⟨s185,p185,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s181,s182,s183,s184,s185,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s181,s182,s183,s184,s185,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
