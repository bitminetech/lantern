import LanternProofs.ARM64.lantern_requests_room.Steps

namespace Lantern.Proofs.ARM64.lantern_requests_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def depositsTrace (e : Env) (a : Args) :=
  [quietEvent e 0,
   readEvent e 1 (a.view+0),
   readEvent e 2 (a.view+16),
   quietEvent e 3,
   quietEvent e 4,
   readEvent e 5 (a.view+8),
   readEvent e 6 (a.view+80),
   quietEvent e 7,
   readEvent e 8 (a.view+96),
   quietEvent e 9,
   readEvent e 10 (a.view+104),
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17]

theorem doDeposits {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 18 ∧
      get t 10 = test1 m a ∧
      Fragment e e.state t (depositsTrace e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 10 (0)).advancePC
  have p1 : At e s1 1 := (p0.write (d := 10) (by decide) _).next
  have w0 := quietStep (i := ⟨0,by decide⟩) ha p0.frame p0.pc rfl rfl
    (show eval a.preset e.prog 0 s0 = s1 from movZStep _ _ 10 0) ⟨rfl,rfl⟩
  let s2 := (put s1 13 (addr (u64At m (a.view+0)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 13) (by decide) _).next
  have w1 := readWordStep (i := ⟨1,by decide⟩) ha p1 (reg := 13) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s3 := (put s2 12 (addr (u64At m (a.view+16)))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have w2 := readWordStep (i := ⟨2,by decide⟩) ha p2 (reg := 12) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s4 := (put s3 12 (get s3 12 - get s3 13)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 12) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval a.preset e.prog 3 s3 = s4 from subRegStep ..) ⟨rfl,rfl⟩
  let s5 := (put s4 12 (get s4 12 >>> 3)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 12) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from rfl) ⟨rfl,rfl⟩
  let s6 := (put s5 14 (addr (u64At m (a.view+8)))).advancePC
  have p6 : At e s6 6 := (p5.write (d := 14) (by decide) _).next
  have w5 := readWordStep (i := ⟨5,by decide⟩) ha p5 (reg := 14) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s7 := (put s6 13 (addr (u64At m (a.view+80)))).advancePC
  have p7 : At e s7 7 := (p6.write (d := 13) (by decide) _).next
  have w6 := readWordStep (i := ⟨6,by decide⟩) ha p6 (reg := 13) (off := 80) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s8 := (put s7 14 (get s7 14 + get s7 13)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 14) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval a.preset e.prog 7 s7 = s8 from addRegStep ..) ⟨rfl,rfl⟩
  let s9 := (put s8 13 (addr (u64At m (a.view+96)))).advancePC
  have p9 : At e s9 9 := (p8.write (d := 13) (by decide) _).next
  have w8 := readWordStep (i := ⟨8,by decide⟩) ha p8 (reg := 13) (off := 96) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s10 := (put s9 14 (get s9 14 + get s9 13)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 14) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from addRegStep ..) ⟨rfl,rfl⟩
  let s11 := (put s10 13 (addr (u64At m (a.view+104)))).advancePC
  have p11 : At e s11 11 := (p10.write (d := 13) (by decide) _).next
  have w10 := readWordStep (i := ⟨10,by decide⟩) ha p10 (reg := 13) (off := 104) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s12 := (put s11 14 (get s11 14 + get s11 13)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 14) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from addRegStep ..) ⟨rfl,rfl⟩
  let s13 := (put s12 13 (get s12 14)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 13) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s14 := (put s13 14 (get s13 14 <<< 1)).advancePC
  have p14 : At e s14 14 := (p13.write (d := 14) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from rfl) ⟨rfl,rfl⟩
  let s15 := (put s14 14 (get s14 14 + get s14 13)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 14) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from addRegStep ..) ⟨rfl,rfl⟩
  let s16 := (put s15 14 (get s15 14 <<< 3)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 14) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from rfl) ⟨rfl,rfl⟩
  let s17 := (put s16 12 (get s16 12 - get s16 14)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 12) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from subRegStep ..) ⟨rfl,rfl⟩
  let s18 := (put s17 10 (get s17 10 ||| get s17 12)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 10) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16) w17)
  refine ⟨s18,p18,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,test1,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_requests_room
