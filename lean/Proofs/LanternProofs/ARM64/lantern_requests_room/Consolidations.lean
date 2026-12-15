import LanternProofs.ARM64.lantern_requests_room.Withdrawals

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

def consolidationsTrace (e : Env) (a : Args) :=
  [readEvent e 30 (a.view+32),
   readEvent e 31 (a.view+48),
   quietEvent e 32,
   quietEvent e 33,
   readEvent e 34 (a.view+40),
   readEvent e 35 (a.view+96),
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38,
   quietEvent e 39]

theorem doConsolidations {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s30 : State}
    (p30 : At e s30 30)
    (hi : get s30 10 = test2 m a) :
    ∃ t, At e t 40 ∧
      get t 10 = test3 m a ∧
      Fragment e s30 t (consolidationsTrace e a) := by
  let s31 := (put s30 13 (addr (u64At m (a.view+32)))).advancePC
  have p31 : At e s31 31 := (p30.write (d := 13) (by decide) _).next
  have w30 := readWordStep (i := ⟨30,by decide⟩) ha p30 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s32 := (put s31 12 (addr (u64At m (a.view+48)))).advancePC
  have p32 : At e s32 32 := (p31.write (d := 12) (by decide) _).next
  have w31 := readWordStep (i := ⟨31,by decide⟩) ha p31 (reg := 12) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s33 := (put s32 12 (get s32 12 - get s32 13)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 12) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from subRegStep ..) ⟨rfl,rfl⟩
  let s34 := (put s33 12 (get s33 12 >>> 3)).advancePC
  have p34 : At e s34 34 := (p33.write (d := 12) (by decide) _).next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl
    (show eval a.preset e.prog 33 s33 = s34 from rfl) ⟨rfl,rfl⟩
  let s35 := (put s34 14 (addr (u64At m (a.view+40)))).advancePC
  have p35 : At e s35 35 := (p34.write (d := 14) (by decide) _).next
  have w34 := readWordStep (i := ⟨34,by decide⟩) ha p34 (reg := 14) (off := 40) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s36 := (put s35 13 (addr (u64At m (a.view+96)))).advancePC
  have p36 : At e s36 36 := (p35.write (d := 13) (by decide) _).next
  have w35 := readWordStep (i := ⟨35,by decide⟩) ha p35 (reg := 13) (off := 96) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s37 := (put s36 14 (get s36 14 + get s36 13)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 14) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from addRegStep ..) ⟨rfl,rfl⟩
  let s38 := (put s37 14 (get s37 14 <<< 1)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 14) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from rfl) ⟨rfl,rfl⟩
  let s39 := (put s38 12 (get s38 12 - get s38 14)).advancePC
  have p39 : At e s39 39 := (p38.write (d := 12) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from subRegStep ..) ⟨rfl,rfl⟩
  let s40 := (put s39 10 (get s39 10 ||| get s39 12)).advancePC
  have p40 : At e s40 40 := (p39.write (d := 10) (by decide) _).next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl
    (show eval a.preset e.prog 39 s39 = s40 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w30 w31) w32) w33) w34) w35) w36) w37) w38) w39)
  refine ⟨s40,p40,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_requests_room
