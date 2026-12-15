import LanternProofs.ARM64.lantern_block_scratch.Steps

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

def sizesTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   quietEvent e 1,
   quietEvent e 2,
   quietEvent e 3,
   quietEvent e 4,
   quietEvent e 5,
   readEvent e 6 (a.view+8),
   quietEvent e 7,
   readEvent e 8 (a.view+16),
   quietEvent e 9]

theorem doSizes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 10 ∧
      get t 10 = ((((addr (field m a 0) <<< 3) <<< 2) + (addr (field m a 0) <<< 3)) <<< 1) + addr (field m a 8) ∧
      get t 12 = (addr (field m a 0) <<< 3) + addr (field m a 16) ∧
      Fragment e e.state t (sizesTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 12 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 12) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 12) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 12 (get s1 12 <<< 3)).advancePC
  have p2 : At e s2 2 := (p1.write (d := 12) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval a.preset e.prog 1 s1 = s2 from rfl) ⟨rfl,rfl⟩
  let s3 := (put s2 10 (get s2 12)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 10) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from regCopy _ _ 10 12) ⟨rfl,rfl⟩
  let s4 := (put s3 10 (get s3 10 <<< 2)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 10) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval a.preset e.prog 3 s3 = s4 from rfl) ⟨rfl,rfl⟩
  let s5 := (put s4 10 (get s4 10 + get s4 12)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 10) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from addRegStep ..) ⟨rfl,rfl⟩
  let s6 := (put s5 10 (get s5 10 <<< 1)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 10) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from rfl) ⟨rfl,rfl⟩
  let s7 := (put s6 13 (addr (u64At m (a.view+8)))).advancePC
  have p7 : At e s7 7 := (p6.write (d := 13) (by decide) _).next
  have w6 := readWordStep (i := ⟨6,by decide⟩) ha p6 (reg := 13) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s8 := (put s7 10 (get s7 10 + get s7 13)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 10) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval a.preset e.prog 7 s7 = s8 from addRegStep ..) ⟨rfl,rfl⟩
  let s9 := (put s8 13 (addr (u64At m (a.view+16)))).advancePC
  have p9 : At e s9 9 := (p8.write (d := 13) (by decide) _).next
  have w8 := readWordStep (i := ⟨8,by decide⟩) ha p8 (reg := 13) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s10 := (put s9 12 (get s9 12 + get s9 13)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 12) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9)
  refine ⟨s10,p10,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
