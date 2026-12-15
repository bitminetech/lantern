import LanternProofs.ARM64.lantern_payload_vote.Sum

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

def verdictTrace (e : Env) (a : Args) :=
  [readEvent e 248 (a.view+48),
   quietEvent e 249,
   quietEvent e 250,
   readEvent e 251 (a.view+32),
   quietEvent e 252,
   quietEvent e 253,
   readEvent e 254 (a.view+40),
   quietEvent e 255,
   quietEvent e 256,
   quietEvent e 257]

theorem doVerdict {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s248 : State}
    (p248 : At e s248 248)
    (hi : get s248 10 = collapse (accumulate m a 8)) :
    ∃ t, At e t 258 ∧
      get t 10 = addr (Lantern.Reference.PayloadVote.ref m a) ∧
      Fragment e s248 t (verdictTrace e a) := by
  let s249 := (put s248 12 (addr (u64At m (a.view+48)))).advancePC
  have p249 : At e s249 249 := (p248.write (d := 12) (by decide) _).next
  have w248 := readWordStep (i := ⟨248,by decide⟩) ha p248 (reg := 12) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s250 := (put s249 12 (get s249 12 - get s249 10)).advancePC
  have p250 : At e s250 250 := (p249.write (d := 12) (by decide) _).next
  have w249 := quietStep (i := ⟨249,by decide⟩) ha p249.frame p249.pc rfl rfl
    (show eval a.preset e.prog 249 s249 = s250 from subRegStep ..) ⟨rfl,rfl⟩
  let s251 := (put s250 12 (get s250 12 >>> 63)).advancePC
  have p251 : At e s251 251 := (p250.write (d := 12) (by decide) _).next
  have w250 := quietStep (i := ⟨250,by decide⟩) ha p250.frame p250.pc rfl rfl
    (show eval a.preset e.prog 250 s250 = s251 from rfl) ⟨rfl,rfl⟩
  let s252 := (put s251 13 (addr (u64At m (a.view+32)))).advancePC
  have p252 : At e s252 252 := (p251.write (d := 13) (by decide) _).next
  have w251 := readWordStep (i := ⟨251,by decide⟩) ha p251 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s253 := (put s252 13 (get s252 13 >>> 63)).advancePC
  have p253 : At e s253 253 := (p252.write (d := 13) (by decide) _).next
  have w252 := quietStep (i := ⟨252,by decide⟩) ha p252.frame p252.pc rfl rfl
    (show eval a.preset e.prog 252 s252 = s253 from rfl) ⟨rfl,rfl⟩
  let s254 := (put s253 12 (get s253 12 ^^^ get s253 13)).advancePC
  have p254 : At e s254 254 := (p253.write (d := 12) (by decide) _).next
  have w253 := quietStep (i := ⟨253,by decide⟩) ha p253.frame p253.pc rfl rfl
    (show eval a.preset e.prog 253 s253 = s254 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s255 := (put s254 15 (addr (u64At m (a.view+40)))).advancePC
  have p255 : At e s255 255 := (p254.write (d := 15) (by decide) _).next
  have w254 := readWordStep (i := ⟨254,by decide⟩) ha p254 (reg := 15) (off := 40) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s256 := (put s255 12 (get s255 12 &&& get s255 15)).advancePC
  have p256 : At e s256 256 := (p255.write (d := 12) (by decide) _).next
  have w255 := quietStep (i := ⟨255,by decide⟩) ha p255.frame p255.pc rfl rfl
    (show eval a.preset e.prog 255 s255 = s256 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s257 := (put s256 12 (get s256 12 ^^^ get s256 13)).advancePC
  have p257 : At e s257 257 := (p256.write (d := 12) (by decide) _).next
  have w256 := quietStep (i := ⟨256,by decide⟩) ha p256.frame p256.pc rfl rfl
    (show eval a.preset e.prog 256 s256 = s257 from regXor _ _ 12 13) ⟨rfl,rfl⟩
  let s258 := (put s257 10 (get s257 12)).advancePC
  have p258 : At e s258 258 := (p257.write (d := 10) (by decide) _).next
  have w257 := quietStep (i := ⟨257,by decide⟩) ha p257.frame p257.pc rfl rfl
    (show eval a.preset e.prog 257 s257 = s258 from regCopy _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w248 w249) w250) w251) w252) w253) w254) w255) w256) w257)
  refine ⟨s258,p258,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s249,s250,s251,s252,s253,s254,s255,s256,s257,s258,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,outcome] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
