import LanternProofs.ARM64.lantern_payload_vote.Group6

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

def count6Trace (e : Env) (a : Args) :=
  [quietEvent e 197,
   quietEvent e 198,
   readEvent e 199 (a.view+16),
   quietEvent e 200,
   quietEvent e 201,
   quietEvent e 202,
   quietEvent e 203,
   quietEvent e 204,
   readEvent e 205 (a.view+24),
   quietEvent e 206,
   quietEvent e 207,
   quietEvent e 208,
   quietEvent e 209]

theorem doCount6 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s197 : State}
    (p197 : At e s197 197)
    (hb : get s197 12 = nibbles (matching m a 6))
    (hi : get s197 10 = accumulate m a 6) :
    ∃ t, At e t 210 ∧
      get t 10 = accumulate m a 7 ∧
      Fragment e s197 t (count6Trace e a) := by
  let s198 := (put s197 13 (get s197 12)).advancePC
  have p198 : At e s198 198 := (p197.write (d := 13) (by decide) _).next
  have w197 := quietStep (i := ⟨197,by decide⟩) ha p197.frame p197.pc rfl rfl
    (show eval a.preset e.prog 197 s197 = s198 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s199 := (put s198 13 (get s198 13 >>> 4)).advancePC
  have p199 : At e s199 199 := (p198.write (d := 13) (by decide) _).next
  have w198 := quietStep (i := ⟨198,by decide⟩) ha p198.frame p198.pc rfl rfl
    (show eval a.preset e.prog 198 s198 = s199 from rfl) ⟨rfl,rfl⟩
  let s200 := (put s199 15 (addr (u64At m (a.view+16)))).advancePC
  have p200 : At e s200 200 := (p199.write (d := 15) (by decide) _).next
  have w199 := readWordStep (i := ⟨199,by decide⟩) ha p199 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s201 := (put s200 13 (get s200 13 &&& get s200 15)).advancePC
  have p201 : At e s201 201 := (p200.write (d := 13) (by decide) _).next
  have w200 := quietStep (i := ⟨200,by decide⟩) ha p200.frame p200.pc rfl rfl
    (show eval a.preset e.prog 200 s200 = s201 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s202 := (put s201 12 (get s201 12 &&& get s201 15)).advancePC
  have p202 : At e s202 202 := (p201.write (d := 12) (by decide) _).next
  have w201 := quietStep (i := ⟨201,by decide⟩) ha p201.frame p201.pc rfl rfl
    (show eval a.preset e.prog 201 s201 = s202 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s203 := (put s202 12 (get s202 12 + get s202 13)).advancePC
  have p203 : At e s203 203 := (p202.write (d := 12) (by decide) _).next
  have w202 := quietStep (i := ⟨202,by decide⟩) ha p202.frame p202.pc rfl rfl
    (show eval a.preset e.prog 202 s202 = s203 from addRegStep ..) ⟨rfl,rfl⟩
  let s204 := (put s203 13 (get s203 12)).advancePC
  have p204 : At e s204 204 := (p203.write (d := 13) (by decide) _).next
  have w203 := quietStep (i := ⟨203,by decide⟩) ha p203.frame p203.pc rfl rfl
    (show eval a.preset e.prog 203 s203 = s204 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s205 := (put s204 13 (get s204 13 >>> 8)).advancePC
  have p205 : At e s205 205 := (p204.write (d := 13) (by decide) _).next
  have w204 := quietStep (i := ⟨204,by decide⟩) ha p204.frame p204.pc rfl rfl
    (show eval a.preset e.prog 204 s204 = s205 from rfl) ⟨rfl,rfl⟩
  let s206 := (put s205 15 (addr (u64At m (a.view+24)))).advancePC
  have p206 : At e s206 206 := (p205.write (d := 15) (by decide) _).next
  have w205 := readWordStep (i := ⟨205,by decide⟩) ha p205 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s207 := (put s206 13 (get s206 13 &&& get s206 15)).advancePC
  have p207 : At e s207 207 := (p206.write (d := 13) (by decide) _).next
  have w206 := quietStep (i := ⟨206,by decide⟩) ha p206.frame p206.pc rfl rfl
    (show eval a.preset e.prog 206 s206 = s207 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s208 := (put s207 12 (get s207 12 &&& get s207 15)).advancePC
  have p208 : At e s208 208 := (p207.write (d := 12) (by decide) _).next
  have w207 := quietStep (i := ⟨207,by decide⟩) ha p207.frame p207.pc rfl rfl
    (show eval a.preset e.prog 207 s207 = s208 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s209 := (put s208 12 (get s208 12 + get s208 13)).advancePC
  have p209 : At e s209 209 := (p208.write (d := 12) (by decide) _).next
  have w208 := quietStep (i := ⟨208,by decide⟩) ha p208.frame p208.pc rfl rfl
    (show eval a.preset e.prog 208 s208 = s209 from addRegStep ..) ⟨rfl,rfl⟩
  let s210 := (put s209 10 (get s209 10 + get s209 12)).advancePC
  have p210 : At e s210 210 := (p209.write (d := 10) (by decide) _).next
  have w209 := quietStep (i := ⟨209,by decide⟩) ha p209.frame p209.pc rfl rfl
    (show eval a.preset e.prog 209 s209 = s210 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w197 w198) w199) w200) w201) w202) w203) w204) w205) w206) w207) w208) w209)
  refine ⟨s210,p210,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s198,s199,s200,s201,s202,s203,s204,s205,s206,s207,s208,s209,s210,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
