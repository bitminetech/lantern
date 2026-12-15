import LanternProofs.ARM64.lantern_payload_vote.Read7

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

def group7Trace (e : Env) (a : Args) :=
  [quietEvent e 215,
   quietEvent e 216,
   readEvent e 217 (a.view+0),
   quietEvent e 218,
   quietEvent e 219,
   quietEvent e 220,
   quietEvent e 221,
   quietEvent e 222,
   readEvent e 223 (a.view+8),
   quietEvent e 224,
   quietEvent e 225,
   quietEvent e 226]

theorem doGroup7 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s215 : State}
    (p215 : At e s215 215)
    (hb : get s215 12 = matching m a 7)
    (hi : get s215 10 = accumulate m a 7) :
    ∃ t, At e t 227 ∧
      get t 12 = nibbles (matching m a 7) ∧
      get t 10 = accumulate m a 7 ∧
      Fragment e s215 t (group7Trace e a) := by
  let s216 := (put s215 13 (get s215 12)).advancePC
  have p216 : At e s216 216 := (p215.write (d := 13) (by decide) _).next
  have w215 := quietStep (i := ⟨215,by decide⟩) ha p215.frame p215.pc rfl rfl
    (show eval a.preset e.prog 215 s215 = s216 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s217 := (put s216 13 (get s216 13 >>> 1)).advancePC
  have p217 : At e s217 217 := (p216.write (d := 13) (by decide) _).next
  have w216 := quietStep (i := ⟨216,by decide⟩) ha p216.frame p216.pc rfl rfl
    (show eval a.preset e.prog 216 s216 = s217 from rfl) ⟨rfl,rfl⟩
  let s218 := (put s217 15 (addr (u64At m (a.view+0)))).advancePC
  have p218 : At e s218 218 := (p217.write (d := 15) (by decide) _).next
  have w217 := readWordStep (i := ⟨217,by decide⟩) ha p217 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s219 := (put s218 13 (get s218 13 &&& get s218 15)).advancePC
  have p219 : At e s219 219 := (p218.write (d := 13) (by decide) _).next
  have w218 := quietStep (i := ⟨218,by decide⟩) ha p218.frame p218.pc rfl rfl
    (show eval a.preset e.prog 218 s218 = s219 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s220 := (put s219 12 (get s219 12 &&& get s219 15)).advancePC
  have p220 : At e s220 220 := (p219.write (d := 12) (by decide) _).next
  have w219 := quietStep (i := ⟨219,by decide⟩) ha p219.frame p219.pc rfl rfl
    (show eval a.preset e.prog 219 s219 = s220 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s221 := (put s220 12 (get s220 12 + get s220 13)).advancePC
  have p221 : At e s221 221 := (p220.write (d := 12) (by decide) _).next
  have w220 := quietStep (i := ⟨220,by decide⟩) ha p220.frame p220.pc rfl rfl
    (show eval a.preset e.prog 220 s220 = s221 from addRegStep ..) ⟨rfl,rfl⟩
  let s222 := (put s221 13 (get s221 12)).advancePC
  have p222 : At e s222 222 := (p221.write (d := 13) (by decide) _).next
  have w221 := quietStep (i := ⟨221,by decide⟩) ha p221.frame p221.pc rfl rfl
    (show eval a.preset e.prog 221 s221 = s222 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s223 := (put s222 13 (get s222 13 >>> 2)).advancePC
  have p223 : At e s223 223 := (p222.write (d := 13) (by decide) _).next
  have w222 := quietStep (i := ⟨222,by decide⟩) ha p222.frame p222.pc rfl rfl
    (show eval a.preset e.prog 222 s222 = s223 from rfl) ⟨rfl,rfl⟩
  let s224 := (put s223 15 (addr (u64At m (a.view+8)))).advancePC
  have p224 : At e s224 224 := (p223.write (d := 15) (by decide) _).next
  have w223 := readWordStep (i := ⟨223,by decide⟩) ha p223 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s225 := (put s224 13 (get s224 13 &&& get s224 15)).advancePC
  have p225 : At e s225 225 := (p224.write (d := 13) (by decide) _).next
  have w224 := quietStep (i := ⟨224,by decide⟩) ha p224.frame p224.pc rfl rfl
    (show eval a.preset e.prog 224 s224 = s225 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s226 := (put s225 12 (get s225 12 &&& get s225 15)).advancePC
  have p226 : At e s226 226 := (p225.write (d := 12) (by decide) _).next
  have w225 := quietStep (i := ⟨225,by decide⟩) ha p225.frame p225.pc rfl rfl
    (show eval a.preset e.prog 225 s225 = s226 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s227 := (put s226 12 (get s226 12 + get s226 13)).advancePC
  have p227 : At e s227 227 := (p226.write (d := 12) (by decide) _).next
  have w226 := quietStep (i := ⟨226,by decide⟩) ha p226.frame p226.pc rfl rfl
    (show eval a.preset e.prog 226 s226 = s227 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w215 w216) w217) w218) w219) w220) w221) w222) w223) w224) w225) w226)
  refine ⟨s227,p227,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s216,s217,s218,s219,s220,s221,s222,s223,s224,s225,s226,s227,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s216,s217,s218,s219,s220,s221,s222,s223,s224,s225,s226,s227,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
