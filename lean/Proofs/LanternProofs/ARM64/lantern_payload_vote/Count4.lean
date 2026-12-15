import LanternProofs.ARM64.lantern_payload_vote.Group4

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

def count4Trace (e : Env) (a : Args) :=
  [quietEvent e 137,
   quietEvent e 138,
   readEvent e 139 (a.view+16),
   quietEvent e 140,
   quietEvent e 141,
   quietEvent e 142,
   quietEvent e 143,
   quietEvent e 144,
   readEvent e 145 (a.view+24),
   quietEvent e 146,
   quietEvent e 147,
   quietEvent e 148,
   quietEvent e 149]

theorem doCount4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s137 : State}
    (p137 : At e s137 137)
    (hb : get s137 12 = nibbles (matching m a 4))
    (hi : get s137 10 = accumulate m a 4) :
    ∃ t, At e t 150 ∧
      get t 10 = accumulate m a 5 ∧
      Fragment e s137 t (count4Trace e a) := by
  let s138 := (put s137 13 (get s137 12)).advancePC
  have p138 : At e s138 138 := (p137.write (d := 13) (by decide) _).next
  have w137 := quietStep (i := ⟨137,by decide⟩) ha p137.frame p137.pc rfl rfl
    (show eval a.preset e.prog 137 s137 = s138 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s139 := (put s138 13 (get s138 13 >>> 4)).advancePC
  have p139 : At e s139 139 := (p138.write (d := 13) (by decide) _).next
  have w138 := quietStep (i := ⟨138,by decide⟩) ha p138.frame p138.pc rfl rfl
    (show eval a.preset e.prog 138 s138 = s139 from rfl) ⟨rfl,rfl⟩
  let s140 := (put s139 15 (addr (u64At m (a.view+16)))).advancePC
  have p140 : At e s140 140 := (p139.write (d := 15) (by decide) _).next
  have w139 := readWordStep (i := ⟨139,by decide⟩) ha p139 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s141 := (put s140 13 (get s140 13 &&& get s140 15)).advancePC
  have p141 : At e s141 141 := (p140.write (d := 13) (by decide) _).next
  have w140 := quietStep (i := ⟨140,by decide⟩) ha p140.frame p140.pc rfl rfl
    (show eval a.preset e.prog 140 s140 = s141 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s142 := (put s141 12 (get s141 12 &&& get s141 15)).advancePC
  have p142 : At e s142 142 := (p141.write (d := 12) (by decide) _).next
  have w141 := quietStep (i := ⟨141,by decide⟩) ha p141.frame p141.pc rfl rfl
    (show eval a.preset e.prog 141 s141 = s142 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s143 := (put s142 12 (get s142 12 + get s142 13)).advancePC
  have p143 : At e s143 143 := (p142.write (d := 12) (by decide) _).next
  have w142 := quietStep (i := ⟨142,by decide⟩) ha p142.frame p142.pc rfl rfl
    (show eval a.preset e.prog 142 s142 = s143 from addRegStep ..) ⟨rfl,rfl⟩
  let s144 := (put s143 13 (get s143 12)).advancePC
  have p144 : At e s144 144 := (p143.write (d := 13) (by decide) _).next
  have w143 := quietStep (i := ⟨143,by decide⟩) ha p143.frame p143.pc rfl rfl
    (show eval a.preset e.prog 143 s143 = s144 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s145 := (put s144 13 (get s144 13 >>> 8)).advancePC
  have p145 : At e s145 145 := (p144.write (d := 13) (by decide) _).next
  have w144 := quietStep (i := ⟨144,by decide⟩) ha p144.frame p144.pc rfl rfl
    (show eval a.preset e.prog 144 s144 = s145 from rfl) ⟨rfl,rfl⟩
  let s146 := (put s145 15 (addr (u64At m (a.view+24)))).advancePC
  have p146 : At e s146 146 := (p145.write (d := 15) (by decide) _).next
  have w145 := readWordStep (i := ⟨145,by decide⟩) ha p145 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s147 := (put s146 13 (get s146 13 &&& get s146 15)).advancePC
  have p147 : At e s147 147 := (p146.write (d := 13) (by decide) _).next
  have w146 := quietStep (i := ⟨146,by decide⟩) ha p146.frame p146.pc rfl rfl
    (show eval a.preset e.prog 146 s146 = s147 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s148 := (put s147 12 (get s147 12 &&& get s147 15)).advancePC
  have p148 : At e s148 148 := (p147.write (d := 12) (by decide) _).next
  have w147 := quietStep (i := ⟨147,by decide⟩) ha p147.frame p147.pc rfl rfl
    (show eval a.preset e.prog 147 s147 = s148 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s149 := (put s148 12 (get s148 12 + get s148 13)).advancePC
  have p149 : At e s149 149 := (p148.write (d := 12) (by decide) _).next
  have w148 := quietStep (i := ⟨148,by decide⟩) ha p148.frame p148.pc rfl rfl
    (show eval a.preset e.prog 148 s148 = s149 from addRegStep ..) ⟨rfl,rfl⟩
  let s150 := (put s149 10 (get s149 10 + get s149 12)).advancePC
  have p150 : At e s150 150 := (p149.write (d := 10) (by decide) _).next
  have w149 := quietStep (i := ⟨149,by decide⟩) ha p149.frame p149.pc rfl rfl
    (show eval a.preset e.prog 149 s149 = s150 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w137 w138) w139) w140) w141) w142) w143) w144) w145) w146) w147) w148) w149)
  refine ⟨s150,p150,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s138,s139,s140,s141,s142,s143,s144,s145,s146,s147,s148,s149,s150,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
