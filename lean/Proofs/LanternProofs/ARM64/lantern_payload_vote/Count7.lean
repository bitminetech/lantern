import LanternProofs.ARM64.lantern_payload_vote.Group7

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

def count7Trace (e : Env) (a : Args) :=
  [quietEvent e 227,
   quietEvent e 228,
   readEvent e 229 (a.view+16),
   quietEvent e 230,
   quietEvent e 231,
   quietEvent e 232,
   quietEvent e 233,
   quietEvent e 234,
   readEvent e 235 (a.view+24),
   quietEvent e 236,
   quietEvent e 237,
   quietEvent e 238,
   quietEvent e 239]

theorem doCount7 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s227 : State}
    (p227 : At e s227 227)
    (hb : get s227 12 = nibbles (matching m a 7))
    (hi : get s227 10 = accumulate m a 7) :
    ∃ t, At e t 240 ∧
      get t 10 = accumulate m a 8 ∧
      Fragment e s227 t (count7Trace e a) := by
  let s228 := (put s227 13 (get s227 12)).advancePC
  have p228 : At e s228 228 := (p227.write (d := 13) (by decide) _).next
  have w227 := quietStep (i := ⟨227,by decide⟩) ha p227.frame p227.pc rfl rfl
    (show eval a.preset e.prog 227 s227 = s228 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s229 := (put s228 13 (get s228 13 >>> 4)).advancePC
  have p229 : At e s229 229 := (p228.write (d := 13) (by decide) _).next
  have w228 := quietStep (i := ⟨228,by decide⟩) ha p228.frame p228.pc rfl rfl
    (show eval a.preset e.prog 228 s228 = s229 from rfl) ⟨rfl,rfl⟩
  let s230 := (put s229 15 (addr (u64At m (a.view+16)))).advancePC
  have p230 : At e s230 230 := (p229.write (d := 15) (by decide) _).next
  have w229 := readWordStep (i := ⟨229,by decide⟩) ha p229 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s231 := (put s230 13 (get s230 13 &&& get s230 15)).advancePC
  have p231 : At e s231 231 := (p230.write (d := 13) (by decide) _).next
  have w230 := quietStep (i := ⟨230,by decide⟩) ha p230.frame p230.pc rfl rfl
    (show eval a.preset e.prog 230 s230 = s231 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s232 := (put s231 12 (get s231 12 &&& get s231 15)).advancePC
  have p232 : At e s232 232 := (p231.write (d := 12) (by decide) _).next
  have w231 := quietStep (i := ⟨231,by decide⟩) ha p231.frame p231.pc rfl rfl
    (show eval a.preset e.prog 231 s231 = s232 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s233 := (put s232 12 (get s232 12 + get s232 13)).advancePC
  have p233 : At e s233 233 := (p232.write (d := 12) (by decide) _).next
  have w232 := quietStep (i := ⟨232,by decide⟩) ha p232.frame p232.pc rfl rfl
    (show eval a.preset e.prog 232 s232 = s233 from addRegStep ..) ⟨rfl,rfl⟩
  let s234 := (put s233 13 (get s233 12)).advancePC
  have p234 : At e s234 234 := (p233.write (d := 13) (by decide) _).next
  have w233 := quietStep (i := ⟨233,by decide⟩) ha p233.frame p233.pc rfl rfl
    (show eval a.preset e.prog 233 s233 = s234 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s235 := (put s234 13 (get s234 13 >>> 8)).advancePC
  have p235 : At e s235 235 := (p234.write (d := 13) (by decide) _).next
  have w234 := quietStep (i := ⟨234,by decide⟩) ha p234.frame p234.pc rfl rfl
    (show eval a.preset e.prog 234 s234 = s235 from rfl) ⟨rfl,rfl⟩
  let s236 := (put s235 15 (addr (u64At m (a.view+24)))).advancePC
  have p236 : At e s236 236 := (p235.write (d := 15) (by decide) _).next
  have w235 := readWordStep (i := ⟨235,by decide⟩) ha p235 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s237 := (put s236 13 (get s236 13 &&& get s236 15)).advancePC
  have p237 : At e s237 237 := (p236.write (d := 13) (by decide) _).next
  have w236 := quietStep (i := ⟨236,by decide⟩) ha p236.frame p236.pc rfl rfl
    (show eval a.preset e.prog 236 s236 = s237 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s238 := (put s237 12 (get s237 12 &&& get s237 15)).advancePC
  have p238 : At e s238 238 := (p237.write (d := 12) (by decide) _).next
  have w237 := quietStep (i := ⟨237,by decide⟩) ha p237.frame p237.pc rfl rfl
    (show eval a.preset e.prog 237 s237 = s238 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s239 := (put s238 12 (get s238 12 + get s238 13)).advancePC
  have p239 : At e s239 239 := (p238.write (d := 12) (by decide) _).next
  have w238 := quietStep (i := ⟨238,by decide⟩) ha p238.frame p238.pc rfl rfl
    (show eval a.preset e.prog 238 s238 = s239 from addRegStep ..) ⟨rfl,rfl⟩
  let s240 := (put s239 10 (get s239 10 + get s239 12)).advancePC
  have p240 : At e s240 240 := (p239.write (d := 10) (by decide) _).next
  have w239 := quietStep (i := ⟨239,by decide⟩) ha p239.frame p239.pc rfl rfl
    (show eval a.preset e.prog 239 s239 = s240 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w227 w228) w229) w230) w231) w232) w233) w234) w235) w236) w237) w238) w239)
  refine ⟨s240,p240,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s228,s229,s230,s231,s232,s233,s234,s235,s236,s237,s238,s239,s240,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
