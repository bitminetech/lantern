import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Bounds

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 250000

set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def lengthEvents (e : Env) (a : Args) :=
  [quietEvent e 6,quietEvent e 7,readEvent e 8 (a.base+72),quietEvent e 9,quietEvent e 10]

theorem inspectLength (he : Entry m a) (ha : admitted e m a) (ok : a.stop ≤ a.bytes)
    (ps : At e s 6) (same : s.mem = e.state.mem) (off : get s 9 = addr a.offset)
    (bytes : get s 10 = addr a.bytes) (stop : get s 11 = addr a.stop)
    (seg : get s 1 = addr a.segment) :
    ∃ t, At e t (if a.room < payload m a then 19 else 11) ∧ t.mem = e.state.mem ∧
      get t 14 = get s 14 ∧ get t 9 = addr a.offset ∧ get t 0 = addr a.base ∧
      get t 12 = addr (payload m a) ∧
      Fragment e s t (lengthEvents e a) := by
  let s6 := s
  have p6 := ps
  let s7 := (put s6 10 (get s6 10 - get s6 11)).advancePC
  have p7 : At e s7 7 := (p6.write (d := 10) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval e.prog 6 s6 = s7 from subRegStep _ _ 11) ⟨rfl,rfl⟩
  let s8 := (put s7 0 (get s7 1 + get s7 9)).advancePC
  have p8 : At e s8 8 := (p7.write (d := 0) (by decide) _).next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
    (show eval e.prog 7 s7 = s8 from baseStep ..) ⟨rfl,rfl⟩
  have base : get s8 0 = addr a.base := by
    simp (disch := decide) only [s8,s7,s6,getNext,getPutSame,getPutOther]
    rw [seg,off];exact (BitVec.ofNat_add ..).symm
  let s9 := (put s8 12 (addr (u64At m (a.base+72)))).advancePC
  have p9 : At e s9 9 := (p8.write (d := 12) (by decide) _).next
  have w8 := readWordStep (reg := 12) (off := 72) (i := ⟨8,by decide⟩) ha p8 same base rfl
    (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (readRecord he ok (d := 72) (by decide) hj)))
  have left : get s9 10 = addr a.room := by
    simp (disch := decide) only [s9,s8,s7,s6,getNext,getPutSame,getPutOther]
    rw [bytes,stop]
    have sum : addr a.room + addr a.stop = addr a.bytes := by
      rw [← show addr (a.room+a.stop) = addr a.room + addr a.stop from BitVec.ofNat_add ..,
        show a.room+a.stop = a.bytes from Nat.sub_add_cancel ok]
    rw [← sum,BitVec.add_sub_cancel]
  have right : get s9 12 = addr (payload m a) := rfl
  have lim : a.room < 2^64 := by have := sizeLt he;unfold Args.room;omega
  have payloadLt : payload m a < 2^64 := DbSize.u64At_lt m (a.base+72)
  let s10 := (s9.setPState (AddWithCarry64 (get s9 10) (~~~get s9 12) true).2).advancePC
  have p10 : At e s10 10 := (p9.flags _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval e.prog 9 s9 = s10 from cmpStep _ _ 10 12) ⟨rfl,rfl⟩
  have castL : (addr (a.room)).toNat = a.room := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lim)]
  have castR : (addr (payload m a)).toNat = payload m a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (payloadLt)]
  let t := s10.setPC (pcAt e (if a.room < payload m a then 19 else 11))
  have sem : eval e.prog 10 s10 = t := by
    change (if ConditionHolds .CC (AddWithCarry64 (get s9 10) (~~~get s9 12) true).2
        then s10.setPC (s10.pc+36) else s10.advancePC) = _
    have skip : s10.pc + 36 = pcAt e 19 := pcForward p10.pc _ (by decide)
    have inc : s10.advancePC = s10.setPC (pcAt e 11) := by
      have hh : s10.advancePC.pc = pcAt e 11 := advancePcAt p10.pc
      rw [← hh];rfl
    simp only [ConditionHolds,subC,left,right,castL,castR,skip,inc,t]
    by_cases h : a.room < payload m a <;> simp [Nat.not_le,h]
  have pt : At e t (if a.room < payload m a then 19 else 11) := ⟨p10.frame.jump _,rfl⟩
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl sem ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w6 w7) w8) w9) w10)
  refine ⟨t,pt,same,?_,?_,?_,?_,all⟩ <;> simp (disch := decide) only [t,s10,s9,s8,s7,s6,getPc,getNext,getFlags,getPutSame,getPutOther,off,seg,payload,Args.base,BitVec.ofNat_add] <;> rfl

end Lantern.Proofs.ARM64.lantern_app_db_record
