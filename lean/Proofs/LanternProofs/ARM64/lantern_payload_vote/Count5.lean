import LanternProofs.ARM64.lantern_payload_vote.Group5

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

def count5Trace (e : Env) (a : Args) :=
  [quietEvent e 167,
   quietEvent e 168,
   readEvent e 169 (a.view+16),
   quietEvent e 170,
   quietEvent e 171,
   quietEvent e 172,
   quietEvent e 173,
   quietEvent e 174,
   readEvent e 175 (a.view+24),
   quietEvent e 176,
   quietEvent e 177,
   quietEvent e 178,
   quietEvent e 179]

theorem doCount5 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s167 : State}
    (p167 : At e s167 167)
    (hb : get s167 12 = nibbles (matching m a 5))
    (hi : get s167 10 = accumulate m a 5) :
    ∃ t, At e t 180 ∧
      get t 10 = accumulate m a 6 ∧
      Fragment e s167 t (count5Trace e a) := by
  let s168 := (put s167 13 (get s167 12)).advancePC
  have p168 : At e s168 168 := (p167.write (d := 13) (by decide) _).next
  have w167 := quietStep (i := ⟨167,by decide⟩) ha p167.frame p167.pc rfl rfl
    (show eval a.preset e.prog 167 s167 = s168 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s169 := (put s168 13 (get s168 13 >>> 4)).advancePC
  have p169 : At e s169 169 := (p168.write (d := 13) (by decide) _).next
  have w168 := quietStep (i := ⟨168,by decide⟩) ha p168.frame p168.pc rfl rfl
    (show eval a.preset e.prog 168 s168 = s169 from rfl) ⟨rfl,rfl⟩
  let s170 := (put s169 15 (addr (u64At m (a.view+16)))).advancePC
  have p170 : At e s170 170 := (p169.write (d := 15) (by decide) _).next
  have w169 := readWordStep (i := ⟨169,by decide⟩) ha p169 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s171 := (put s170 13 (get s170 13 &&& get s170 15)).advancePC
  have p171 : At e s171 171 := (p170.write (d := 13) (by decide) _).next
  have w170 := quietStep (i := ⟨170,by decide⟩) ha p170.frame p170.pc rfl rfl
    (show eval a.preset e.prog 170 s170 = s171 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s172 := (put s171 12 (get s171 12 &&& get s171 15)).advancePC
  have p172 : At e s172 172 := (p171.write (d := 12) (by decide) _).next
  have w171 := quietStep (i := ⟨171,by decide⟩) ha p171.frame p171.pc rfl rfl
    (show eval a.preset e.prog 171 s171 = s172 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s173 := (put s172 12 (get s172 12 + get s172 13)).advancePC
  have p173 : At e s173 173 := (p172.write (d := 12) (by decide) _).next
  have w172 := quietStep (i := ⟨172,by decide⟩) ha p172.frame p172.pc rfl rfl
    (show eval a.preset e.prog 172 s172 = s173 from addRegStep ..) ⟨rfl,rfl⟩
  let s174 := (put s173 13 (get s173 12)).advancePC
  have p174 : At e s174 174 := (p173.write (d := 13) (by decide) _).next
  have w173 := quietStep (i := ⟨173,by decide⟩) ha p173.frame p173.pc rfl rfl
    (show eval a.preset e.prog 173 s173 = s174 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s175 := (put s174 13 (get s174 13 >>> 8)).advancePC
  have p175 : At e s175 175 := (p174.write (d := 13) (by decide) _).next
  have w174 := quietStep (i := ⟨174,by decide⟩) ha p174.frame p174.pc rfl rfl
    (show eval a.preset e.prog 174 s174 = s175 from rfl) ⟨rfl,rfl⟩
  let s176 := (put s175 15 (addr (u64At m (a.view+24)))).advancePC
  have p176 : At e s176 176 := (p175.write (d := 15) (by decide) _).next
  have w175 := readWordStep (i := ⟨175,by decide⟩) ha p175 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s177 := (put s176 13 (get s176 13 &&& get s176 15)).advancePC
  have p177 : At e s177 177 := (p176.write (d := 13) (by decide) _).next
  have w176 := quietStep (i := ⟨176,by decide⟩) ha p176.frame p176.pc rfl rfl
    (show eval a.preset e.prog 176 s176 = s177 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s178 := (put s177 12 (get s177 12 &&& get s177 15)).advancePC
  have p178 : At e s178 178 := (p177.write (d := 12) (by decide) _).next
  have w177 := quietStep (i := ⟨177,by decide⟩) ha p177.frame p177.pc rfl rfl
    (show eval a.preset e.prog 177 s177 = s178 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s179 := (put s178 12 (get s178 12 + get s178 13)).advancePC
  have p179 : At e s179 179 := (p178.write (d := 12) (by decide) _).next
  have w178 := quietStep (i := ⟨178,by decide⟩) ha p178.frame p178.pc rfl rfl
    (show eval a.preset e.prog 178 s178 = s179 from addRegStep ..) ⟨rfl,rfl⟩
  let s180 := (put s179 10 (get s179 10 + get s179 12)).advancePC
  have p180 : At e s180 180 := (p179.write (d := 10) (by decide) _).next
  have w179 := quietStep (i := ⟨179,by decide⟩) ha p179.frame p179.pc rfl rfl
    (show eval a.preset e.prog 179 s179 = s180 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w167 w168) w169) w170) w171) w172) w173) w174) w175) w176) w177) w178) w179)
  refine ⟨s180,p180,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s168,s169,s170,s171,s172,s173,s174,s175,s176,s177,s178,s179,s180,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
