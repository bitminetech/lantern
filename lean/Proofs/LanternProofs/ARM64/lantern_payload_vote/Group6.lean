import LanternProofs.ARM64.lantern_payload_vote.Read6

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

def group6Trace (e : Env) (a : Args) :=
  [quietEvent e 185,
   quietEvent e 186,
   readEvent e 187 (a.view+0),
   quietEvent e 188,
   quietEvent e 189,
   quietEvent e 190,
   quietEvent e 191,
   quietEvent e 192,
   readEvent e 193 (a.view+8),
   quietEvent e 194,
   quietEvent e 195,
   quietEvent e 196]

theorem doGroup6 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s185 : State}
    (p185 : At e s185 185)
    (hb : get s185 12 = matching m a 6)
    (hi : get s185 10 = accumulate m a 6) :
    ∃ t, At e t 197 ∧
      get t 12 = nibbles (matching m a 6) ∧
      get t 10 = accumulate m a 6 ∧
      Fragment e s185 t (group6Trace e a) := by
  let s186 := (put s185 13 (get s185 12)).advancePC
  have p186 : At e s186 186 := (p185.write (d := 13) (by decide) _).next
  have w185 := quietStep (i := ⟨185,by decide⟩) ha p185.frame p185.pc rfl rfl
    (show eval a.preset e.prog 185 s185 = s186 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s187 := (put s186 13 (get s186 13 >>> 1)).advancePC
  have p187 : At e s187 187 := (p186.write (d := 13) (by decide) _).next
  have w186 := quietStep (i := ⟨186,by decide⟩) ha p186.frame p186.pc rfl rfl
    (show eval a.preset e.prog 186 s186 = s187 from rfl) ⟨rfl,rfl⟩
  let s188 := (put s187 15 (addr (u64At m (a.view+0)))).advancePC
  have p188 : At e s188 188 := (p187.write (d := 15) (by decide) _).next
  have w187 := readWordStep (i := ⟨187,by decide⟩) ha p187 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s189 := (put s188 13 (get s188 13 &&& get s188 15)).advancePC
  have p189 : At e s189 189 := (p188.write (d := 13) (by decide) _).next
  have w188 := quietStep (i := ⟨188,by decide⟩) ha p188.frame p188.pc rfl rfl
    (show eval a.preset e.prog 188 s188 = s189 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s190 := (put s189 12 (get s189 12 &&& get s189 15)).advancePC
  have p190 : At e s190 190 := (p189.write (d := 12) (by decide) _).next
  have w189 := quietStep (i := ⟨189,by decide⟩) ha p189.frame p189.pc rfl rfl
    (show eval a.preset e.prog 189 s189 = s190 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s191 := (put s190 12 (get s190 12 + get s190 13)).advancePC
  have p191 : At e s191 191 := (p190.write (d := 12) (by decide) _).next
  have w190 := quietStep (i := ⟨190,by decide⟩) ha p190.frame p190.pc rfl rfl
    (show eval a.preset e.prog 190 s190 = s191 from addRegStep ..) ⟨rfl,rfl⟩
  let s192 := (put s191 13 (get s191 12)).advancePC
  have p192 : At e s192 192 := (p191.write (d := 13) (by decide) _).next
  have w191 := quietStep (i := ⟨191,by decide⟩) ha p191.frame p191.pc rfl rfl
    (show eval a.preset e.prog 191 s191 = s192 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s193 := (put s192 13 (get s192 13 >>> 2)).advancePC
  have p193 : At e s193 193 := (p192.write (d := 13) (by decide) _).next
  have w192 := quietStep (i := ⟨192,by decide⟩) ha p192.frame p192.pc rfl rfl
    (show eval a.preset e.prog 192 s192 = s193 from rfl) ⟨rfl,rfl⟩
  let s194 := (put s193 15 (addr (u64At m (a.view+8)))).advancePC
  have p194 : At e s194 194 := (p193.write (d := 15) (by decide) _).next
  have w193 := readWordStep (i := ⟨193,by decide⟩) ha p193 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s195 := (put s194 13 (get s194 13 &&& get s194 15)).advancePC
  have p195 : At e s195 195 := (p194.write (d := 13) (by decide) _).next
  have w194 := quietStep (i := ⟨194,by decide⟩) ha p194.frame p194.pc rfl rfl
    (show eval a.preset e.prog 194 s194 = s195 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s196 := (put s195 12 (get s195 12 &&& get s195 15)).advancePC
  have p196 : At e s196 196 := (p195.write (d := 12) (by decide) _).next
  have w195 := quietStep (i := ⟨195,by decide⟩) ha p195.frame p195.pc rfl rfl
    (show eval a.preset e.prog 195 s195 = s196 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s197 := (put s196 12 (get s196 12 + get s196 13)).advancePC
  have p197 : At e s197 197 := (p196.write (d := 12) (by decide) _).next
  have w196 := quietStep (i := ⟨196,by decide⟩) ha p196.frame p196.pc rfl rfl
    (show eval a.preset e.prog 196 s196 = s197 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w185 w186) w187) w188) w189) w190) w191) w192) w193) w194) w195) w196)
  refine ⟨s197,p197,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s186,s187,s188,s189,s190,s191,s192,s193,s194,s195,s196,s197,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s186,s187,s188,s189,s190,s191,s192,s193,s194,s195,s196,s197,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
