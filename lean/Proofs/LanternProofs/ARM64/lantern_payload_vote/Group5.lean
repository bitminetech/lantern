import LanternProofs.ARM64.lantern_payload_vote.Read5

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

def group5Trace (e : Env) (a : Args) :=
  [quietEvent e 155,
   quietEvent e 156,
   readEvent e 157 (a.view+0),
   quietEvent e 158,
   quietEvent e 159,
   quietEvent e 160,
   quietEvent e 161,
   quietEvent e 162,
   readEvent e 163 (a.view+8),
   quietEvent e 164,
   quietEvent e 165,
   quietEvent e 166]

theorem doGroup5 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s155 : State}
    (p155 : At e s155 155)
    (hb : get s155 12 = matching m a 5)
    (hi : get s155 10 = accumulate m a 5) :
    ∃ t, At e t 167 ∧
      get t 12 = nibbles (matching m a 5) ∧
      get t 10 = accumulate m a 5 ∧
      Fragment e s155 t (group5Trace e a) := by
  let s156 := (put s155 13 (get s155 12)).advancePC
  have p156 : At e s156 156 := (p155.write (d := 13) (by decide) _).next
  have w155 := quietStep (i := ⟨155,by decide⟩) ha p155.frame p155.pc rfl rfl
    (show eval a.preset e.prog 155 s155 = s156 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s157 := (put s156 13 (get s156 13 >>> 1)).advancePC
  have p157 : At e s157 157 := (p156.write (d := 13) (by decide) _).next
  have w156 := quietStep (i := ⟨156,by decide⟩) ha p156.frame p156.pc rfl rfl
    (show eval a.preset e.prog 156 s156 = s157 from rfl) ⟨rfl,rfl⟩
  let s158 := (put s157 15 (addr (u64At m (a.view+0)))).advancePC
  have p158 : At e s158 158 := (p157.write (d := 15) (by decide) _).next
  have w157 := readWordStep (i := ⟨157,by decide⟩) ha p157 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s159 := (put s158 13 (get s158 13 &&& get s158 15)).advancePC
  have p159 : At e s159 159 := (p158.write (d := 13) (by decide) _).next
  have w158 := quietStep (i := ⟨158,by decide⟩) ha p158.frame p158.pc rfl rfl
    (show eval a.preset e.prog 158 s158 = s159 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s160 := (put s159 12 (get s159 12 &&& get s159 15)).advancePC
  have p160 : At e s160 160 := (p159.write (d := 12) (by decide) _).next
  have w159 := quietStep (i := ⟨159,by decide⟩) ha p159.frame p159.pc rfl rfl
    (show eval a.preset e.prog 159 s159 = s160 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s161 := (put s160 12 (get s160 12 + get s160 13)).advancePC
  have p161 : At e s161 161 := (p160.write (d := 12) (by decide) _).next
  have w160 := quietStep (i := ⟨160,by decide⟩) ha p160.frame p160.pc rfl rfl
    (show eval a.preset e.prog 160 s160 = s161 from addRegStep ..) ⟨rfl,rfl⟩
  let s162 := (put s161 13 (get s161 12)).advancePC
  have p162 : At e s162 162 := (p161.write (d := 13) (by decide) _).next
  have w161 := quietStep (i := ⟨161,by decide⟩) ha p161.frame p161.pc rfl rfl
    (show eval a.preset e.prog 161 s161 = s162 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s163 := (put s162 13 (get s162 13 >>> 2)).advancePC
  have p163 : At e s163 163 := (p162.write (d := 13) (by decide) _).next
  have w162 := quietStep (i := ⟨162,by decide⟩) ha p162.frame p162.pc rfl rfl
    (show eval a.preset e.prog 162 s162 = s163 from rfl) ⟨rfl,rfl⟩
  let s164 := (put s163 15 (addr (u64At m (a.view+8)))).advancePC
  have p164 : At e s164 164 := (p163.write (d := 15) (by decide) _).next
  have w163 := readWordStep (i := ⟨163,by decide⟩) ha p163 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s165 := (put s164 13 (get s164 13 &&& get s164 15)).advancePC
  have p165 : At e s165 165 := (p164.write (d := 13) (by decide) _).next
  have w164 := quietStep (i := ⟨164,by decide⟩) ha p164.frame p164.pc rfl rfl
    (show eval a.preset e.prog 164 s164 = s165 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s166 := (put s165 12 (get s165 12 &&& get s165 15)).advancePC
  have p166 : At e s166 166 := (p165.write (d := 12) (by decide) _).next
  have w165 := quietStep (i := ⟨165,by decide⟩) ha p165.frame p165.pc rfl rfl
    (show eval a.preset e.prog 165 s165 = s166 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s167 := (put s166 12 (get s166 12 + get s166 13)).advancePC
  have p167 : At e s167 167 := (p166.write (d := 12) (by decide) _).next
  have w166 := quietStep (i := ⟨166,by decide⟩) ha p166.frame p166.pc rfl rfl
    (show eval a.preset e.prog 166 s166 = s167 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w155 w156) w157) w158) w159) w160) w161) w162) w163) w164) w165) w166)
  refine ⟨s167,p167,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s156,s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s156,s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
