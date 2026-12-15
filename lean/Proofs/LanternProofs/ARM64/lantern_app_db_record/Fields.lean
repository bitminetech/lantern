import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Length

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def checkEvents (e : Env) (a : Args) :=
  [readEvent e 11 (a.base+56),readEvent e 12 (a.base+64),quietEvent e 13,quietEvent e 14,quietEvent e 15,quietEvent e 16,quietEvent e 17]

def hitEvents (e : Env) :=
  [quietEvent e 18]

theorem inspectFields (he : Entry m a) (ha : admitted e m a) (ok : a.stop ≤ a.bytes)
    {sz part n : Nat} (szEq : u64At m (a.base+56) = sz) (partEq : u64At m (a.base+64) = part)
    (ps : At e s 11) (same : s.mem = e.state.mem)
    (base : get s 0 = addr a.base) (count : get s 12 = addr n) :
    ∃ t, At e t
      (if (addr sz - addr n - 24) ||| (addr part - 24) = 0 then 18 else 19) ∧
      t.mem = e.state.mem ∧ get t 14 = get s 14 ∧ get t 9 = get s 9 ∧
      Fragment e s t (checkEvents e a) := by
  let s11 := s
  have p11 := ps
  let v := (addr sz - addr n - 24) ||| (addr part - 24)
  let s12 := (put s11 10 (addr sz)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 10) (by decide) _).next
  have w11 : Fragment e s11 s12 [readEvent e 11 (a.base+56)] := by
    unfold s12;rw [← szEq]
    exact readWordStep (reg := 10) (off := 56) (i := ⟨11,by decide⟩) ha p11 same base rfl
      (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (readRecord he ok (d := 56) (by decide) hj)))
  let s13 := (put s12 11 (addr part)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 11) (by decide) _).next
  have w12 : Fragment e s12 s13 [readEvent e 12 (a.base+64)] := by
    unfold s13;rw [← partEq]
    exact readWordStep (reg := 11) (off := 64) (i := ⟨12,by decide⟩) ha p12 same base rfl
      (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (readRecord he ok (d := 64) (by decide) hj)))
  let s14 := (put s13 10 (get s13 10 - get s13 12)).advancePC
  have p14 : At e s14 14 := (p13.write (d := 10) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval e.prog 13 s13 = s14 from subRegStep _ _ 12) ⟨rfl,rfl⟩
  let s15 := (put s14 10 (get s14 10 - 24)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 10) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval e.prog 14 s14 = s15 from subImmStep _ _ 10) ⟨rfl,rfl⟩
  let s16 := (put s15 11 (get s15 11 - 24)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 11) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval e.prog 15 s15 = s16 from subImmStep _ _ 11) ⟨rfl,rfl⟩
  let s17 := (put s16 10 (get s16 10 ||| get s16 11)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 10) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval e.prog 16 s16 = s17 from combineStep ..) ⟨rfl,rfl⟩
  have test : get s17 10 = v := by
    simp (disch := decide) only [s17,s16,s15,s14,s13,s12,s11,getNext,getPutSame,getPutOther,count,v]
  let t := s17.setPC (pcAt e (if v = 0 then 18 else 19))
  have sem : eval e.prog 17 s17 = t := by
    change e.prog.evalInst (.cbz .W64 true (r 10) 8) s17 = _
    have skip : s17.pc + 8 = pcAt e 19 := pcForward p17.pc _ (by decide)
    have inc : s17.advancePC = s17.setPC (pcAt e 18) := by
      have hh : s17.advancePC.pc = pcAt e 18 := advancePcAt p17.pc
      rw [← hh];rfl
    rw [branchStep,test,skip,inc];unfold t;split <;> rfl
  have pt : At e t (if v = 0 then 18 else 19) := ⟨p17.frame.jump _,rfl⟩
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl sem ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w11 w12) w13) w14) w15) w16) w17)
  refine ⟨t,pt,same,?_,?_,all⟩
  · simp (disch := decide) only [t,s17,s16,s15,s14,s13,s12,s11,getNext,getPc,getPutOther]
  · simp (disch := decide) only [t,s17,s16,s15,s14,s13,s12,s11,getNext,getPc,getPutOther]

theorem found (ha : admitted e m a) (ps : At e s 18) (off : get s 9 = addr a.offset) :
    ∃ t, At e t 19 ∧ t.mem = s.mem ∧ get t 14 = addr (a.offset+56) ∧
      Fragment e s t (hitEvents e) := by
  let s18 := s
  have p18 := ps
  let s19 := (put s18 14 (get s18 9 + 56)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 14) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval e.prog 18 s18 = s19 from addImmStep _ _ 14 9 56) ⟨rfl,rfl⟩
  have all := w18
  refine ⟨s19,p19,rfl,?_,all⟩
  change get s 9 + 56 = _
  rw [off];exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.ARM64.lantern_app_db_record
