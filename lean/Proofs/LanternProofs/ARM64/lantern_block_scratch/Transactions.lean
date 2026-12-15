import LanternProofs.ARM64.lantern_block_scratch.LoadTransactions

namespace Lantern.Proofs.ARM64.lantern_block_scratch

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def transactionsTrace (e : Env) (_a : Args) :=
  [quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59,
   quietEvent e 60,
   quietEvent e 61,
   quietEvent e 62,
   quietEvent e 63,
   quietEvent e 64,
   quietEvent e 65,
   quietEvent e 66,
   quietEvent e 67,
   quietEvent e 68,
   quietEvent e 69,
   quietEvent e 70]

theorem doTransactions {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s57 : State}
    (p57 : At e s57 57)
    (hi : get s57 10 = test3 m a)
    (hb : get s57 12 = addr (field m a 40) + addr (field m a 48)) :
    ∃ t, At e t 71 ∧
      get t 10 = addr (Lantern.Reference.BlockScratch.ref m a) ∧
      Fragment e s57 t (transactionsTrace e a) := by
  let s58 := (put s57 13 (get s57 12)).advancePC
  have p58 : At e s58 58 := (p57.write (d := 13) (by decide) _).next
  have w57 := quietStep (i := ⟨57,by decide⟩) ha p57.frame p57.pc rfl rfl
    (show eval a.preset e.prog 57 s57 = s58 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s59 := (put s58 13 (get s58 13 - get s58 10)).advancePC
  have p59 : At e s59 59 := (p58.write (d := 13) (by decide) _).next
  have w58 := quietStep (i := ⟨58,by decide⟩) ha p58.frame p58.pc rfl rfl
    (show eval a.preset e.prog 58 s58 = s59 from subRegStep ..) ⟨rfl,rfl⟩
  let s60 := (put s59 15 (0)).advancePC
  have p60 : At e s60 60 := (p59.write (d := 15) (by decide) _).next
  have w59 := quietStep (i := ⟨59,by decide⟩) ha p59.frame p59.pc rfl rfl
    (show eval a.preset e.prog 59 s59 = s60 from movZStep _ _ 15 0) ⟨rfl,rfl⟩
  let s61 := (put s60 15 (get s60 15 - 1)).advancePC
  have p61 : At e s61 61 := (p60.write (d := 15) (by decide) _).next
  have w60 := quietStep (i := ⟨60,by decide⟩) ha p60.frame p60.pc rfl rfl
    (show eval a.preset e.prog 60 s60 = s61 from decrease _ _ 15) ⟨rfl,rfl⟩
  let s62 := (put s61 15 (get s61 15 - get s61 12)).advancePC
  have p62 : At e s62 62 := (p61.write (d := 15) (by decide) _).next
  have w61 := quietStep (i := ⟨61,by decide⟩) ha p61.frame p61.pc rfl rfl
    (show eval a.preset e.prog 61 s61 = s62 from subRegStep ..) ⟨rfl,rfl⟩
  let s63 := (put s62 12 (get s62 10)).advancePC
  have p63 : At e s63 63 := (p62.write (d := 12) (by decide) _).next
  have w62 := quietStep (i := ⟨62,by decide⟩) ha p62.frame p62.pc rfl rfl
    (show eval a.preset e.prog 62 s62 = s63 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s64 := (put s63 12 (get s63 12 ||| get s63 15)).advancePC
  have p64 : At e s64 64 := (p63.write (d := 12) (by decide) _).next
  have w63 := quietStep (i := ⟨63,by decide⟩) ha p63.frame p63.pc rfl rfl
    (show eval a.preset e.prog 63 s63 = s64 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s65 := (put s64 12 (get s64 12 &&& get s64 13)).advancePC
  have p65 : At e s65 65 := (p64.write (d := 12) (by decide) _).next
  have w64 := quietStep (i := ⟨64,by decide⟩) ha p64.frame p64.pc rfl rfl
    (show eval a.preset e.prog 64 s64 = s65 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  let s66 := (put s65 15 (get s65 15 &&& get s65 10)).advancePC
  have p66 : At e s66 66 := (p65.write (d := 15) (by decide) _).next
  have w65 := quietStep (i := ⟨65,by decide⟩) ha p65.frame p65.pc rfl rfl
    (show eval a.preset e.prog 65 s65 = s66 from regAnd _ _ 15 10) ⟨rfl,rfl⟩
  let s67 := (put s66 12 (get s66 12 ||| get s66 15)).advancePC
  have p67 : At e s67 67 := (p66.write (d := 12) (by decide) _).next
  have w66 := quietStep (i := ⟨66,by decide⟩) ha p66.frame p66.pc rfl rfl
    (show eval a.preset e.prog 66 s66 = s67 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s68 := (put s67 12 (get s67 12 >>> 63)).advancePC
  have p68 : At e s68 68 := (p67.write (d := 12) (by decide) _).next
  have w67 := quietStep (i := ⟨67,by decide⟩) ha p67.frame p67.pc rfl rfl
    (show eval a.preset e.prog 67 s67 = s68 from rfl) ⟨rfl,rfl⟩
  let s69 := (put s68 12 (get s68 12 - 1)).advancePC
  have p69 : At e s69 69 := (p68.write (d := 12) (by decide) _).next
  have w68 := quietStep (i := ⟨68,by decide⟩) ha p68.frame p68.pc rfl rfl
    (show eval a.preset e.prog 68 s68 = s69 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s70 := (put s69 13 (get s69 13 &&& get s69 12)).advancePC
  have p70 : At e s70 70 := (p69.write (d := 13) (by decide) _).next
  have w69 := quietStep (i := ⟨69,by decide⟩) ha p69.frame p69.pc rfl rfl
    (show eval a.preset e.prog 69 s69 = s70 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s71 := (put s70 10 (get s70 10 + get s70 13)).advancePC
  have p71 : At e s71 71 := (p70.write (d := 10) (by decide) _).next
  have w70 := quietStep (i := ⟨70,by decide⟩) ha p70.frame p70.pc rfl rfl
    (show eval a.preset e.prog 70 s70 = s71 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w57 w58) w59) w60) w61) w62) w63) w64) w65) w66) w67) w68) w69) w70)
  refine ⟨s71,p71,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,hi,hb,test4,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
