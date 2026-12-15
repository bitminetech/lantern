import LanternProofs.ARM64.lantern_produce_bid_parts.Steps

namespace Lantern.Proofs.ARM64.lantern_produce_bid_parts

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ProduceBidParts

set_option maxHeartbeats 4000000

def offsetsTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   readEvent e 1 (a.view+8),
   readEvent e 2 (a.view+16),
   readEvent e 3 (a.view+24),
   readEvent e 4 (a.view+32),
   quietEvent e 5,
   quietEvent e 6,
   quietEvent e 7,
   quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12]

theorem doOffsets {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 13 ∧
      get t 12 = addr (word0 m a) ∧
      get t 11 = addr (word1 m a) ∧
      get t 15 = addr (word2 m a) ∧
      get t 14 = addr (word3 m a) ∧
      get t 9 = addr (word4 m a) ∧
      get t 13 = addr (word5 m a) ∧
      get t 10 = addr (word6 m a) ∧
      Fragment e e.state t (offsetsTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 12 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 12) (by decide) _).next
  have w0 := readWordStep (i := ⟨0,by decide⟩) ha p0 (reg := 12) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s2 := (put s1 11 (addr (u64At m (a.view+8)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 11) (by decide) _).next
  have w1 := readWordStep (i := ⟨1,by decide⟩) ha p1 (reg := 11) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s3 := (put s2 14 (addr (u64At m (a.view+16)))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 14) (by decide) _).next
  have w2 := readWordStep (i := ⟨2,by decide⟩) ha p2 (reg := 14) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s4 := (put s3 13 (addr (u64At m (a.view+24)))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 13) (by decide) _).next
  have w3 := readWordStep (i := ⟨3,by decide⟩) ha p3 (reg := 13) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s5 := (put s4 10 (addr (u64At m (a.view+32)))).advancePC
  have p5 : At e s5 5 := (p4.write (d := 10) (by decide) _).next
  have w4 := readWordStep (i := ⟨4,by decide⟩) ha p4 (reg := 10) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s6 := (put s5 15 (get s5 14)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 15) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from regCopy _ _ 15 14) ⟨rfl,rfl⟩
  let s7 := (put s6 15 (get s6 15 - get s6 11)).advancePC
  have p7 : At e s7 7 := (p6.write (d := 15) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from subRegStep ..) ⟨rfl,rfl⟩
  let s8 := (put s7 9 (get s7 13)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 9) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval a.preset e.prog 7 s7 = s8 from regCopy _ _ 9 13) ⟨rfl,rfl⟩
  let s9 := (put s8 9 (get s8 9 - get s8 14)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 9) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from subRegStep ..) ⟨rfl,rfl⟩
  let s10 := (put s9 11 (get s9 11 + get s9 12)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 11) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from addRegStep ..) ⟨rfl,rfl⟩
  let s11 := (put s10 14 (get s10 14 + get s10 12)).advancePC
  have p11 : At e s11 11 := (p10.write (d := 14) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from addRegStep ..) ⟨rfl,rfl⟩
  let s12 := (put s11 13 (get s11 13 + get s11 12)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 13) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from addRegStep ..) ⟨rfl,rfl⟩
  let s13 := (put s12 10 (get s12 10 - get s12 13)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 10) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12)
  obtain ⟨h2,h4,h6⟩ := differences he
  simp only [msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq] at h2 h4 h6
  refine ⟨s13,p13,?_,?_,?_,?_,?_,?_,?_,all⟩
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word0,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word1,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h2
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word3,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h4
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word5,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h6

end Lantern.Proofs.ARM64.lantern_produce_bid_parts
