import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Steps

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def boundsEvents (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),readEvent e 1 (a.view+8),quietEvent e 2,quietEvent e 3,quietEvent e 4,quietEvent e 5]

theorem inspect (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if a.bytes < a.stop then 19 else 6) ∧ t.mem = e.state.mem ∧
      get t 14 = 0 ∧ get t 9 = addr a.offset ∧ get t 10 = addr a.bytes ∧
      get t 11 = addr a.stop ∧ get t 1 = addr a.segment ∧
      Fragment e e.state t (boundsEvents e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have view : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 9 (addr (u64At m (a.view+0)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 := readWordStep (reg := 9) (off := 0) (i := ⟨0,by decide⟩) ha p0 rfl view rfl
    (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (readHeader he (d := 0) (by decide) hj)))
  let s2 := (put s1 10 (addr (u64At m (a.view+8)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 10) (by decide) _).next
  have w1 := readWordStep (reg := 10) (off := 8) (i := ⟨1,by decide⟩) ha p1 rfl view rfl
    (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (readHeader he (d := 8) (by decide) hj)))
  let s3 := (put s2 14 (0)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 14) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 2 s2 = s3 from movZStep _ _ 14 0) ⟨rfl,rfl⟩
  let s4 := (put s3 11 (get s3 9 + 80)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 11) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 3 s3 = s4 from addImmStep _ _ 11 9 80) ⟨rfl,rfl⟩
  have off : get s4 9 = addr a.offset := congrArg addr he.off
  have left : get s4 10 = addr a.bytes := congrArg addr he.size
  have right : get s4 11 = addr a.stop := by
    change get s4 9 + 80 = _
    rw [off];exact (BitVec.ofNat_add ..).symm
  have segment : get s4 1 = addr a.segment := ha.2.argRegs 1 (by simp [argsList])
  let s5 := (s4.setPState (AddWithCarry64 (get s4 10) (~~~get s4 11) true).2).advancePC
  have p5 : At e s5 5 := (p4.flags _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval e.prog 4 s4 = s5 from cmpStep _ _ 10 11) ⟨rfl,rfl⟩
  have castL : (addr (a.bytes)).toNat = a.bytes := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeLt he)]
  have castR : (addr (a.stop)).toNat = a.stop := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (stopLt he)]
  let t := s5.setPC (pcAt e (if a.bytes < a.stop then 19 else 6))
  have sem : eval e.prog 5 s5 = t := by
    change (if ConditionHolds .CC (AddWithCarry64 (get s4 10) (~~~get s4 11) true).2
        then s5.setPC (s5.pc+56) else s5.advancePC) = _
    have skip : s5.pc + 56 = pcAt e 19 := pcForward p5.pc _ (by decide)
    have inc : s5.advancePC = s5.setPC (pcAt e 6) := by
      have hh : s5.advancePC.pc = pcAt e 6 := advancePcAt p5.pc
      rw [← hh];rfl
    simp only [ConditionHolds,subC,left,right,castL,castR,skip,inc,t]
    by_cases h : a.bytes < a.stop <;> simp [Nat.not_le,h]
  have pt : At e t (if a.bytes < a.stop then 19 else 6) := ⟨p5.frame.jump _,rfl⟩
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl sem ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5)
  exact ⟨t,pt,rfl,rfl,off,left,right,segment,all⟩

end Lantern.Proofs.ARM64.lantern_app_db_record
