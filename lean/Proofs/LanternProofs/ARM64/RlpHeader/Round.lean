import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Steps

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (a : Args) (j : Nat) :=
  [byteEvent e 9 (port a j),quietEvent e 10,quietEvent e 11,quietEvent e 12,quietEvent e 13,quietEvent e 14]

theorem oneRound (he : Entry m a) (ha : admitted forward e m a)
    (pos : At e s 9) {j v b0 : Nat} (hj : j < 8) (hv : v < 2^64)
    (val : get s 9 = addr v) (tag0 : get s 10 = addr b0)
    (count : get s 11 = addr (cursor forward j)) (ptr : get s 12 = addr (port a j))
    (_fr : Framed m a s.mem.read8) :
    ∃ t, At e t (if v/256 = 0 then 15 else 9) ∧
      get t 9 = addr (v/256) ∧ get t 10 = addr (b0+1) ∧
      get t 11 = addr (cursor forward (j+1)) ∧ get t 12 = addr (port a (j+1)) ∧
      ByteStore s.mem.read8 t.mem.read8 (port a j) (UInt8.ofNat v) ∧
      Fragment e s t (roundEvents e a j) := by
  have hz : addr (v/256) = 0 ↔ v/256 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  obtain ⟨s10,p10,regs,st,w9⟩ := saveByte (i := ⟨9,by decide⟩) he ha pos 9 rfl (by omega) ptr val
  let s11 := (put s10 12 (addr (port a (j+1)))).advancePC
  have p11 : At e s11 11 := (p10.write (d := 12) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval forward e.prog 10 s10 = s11 from by
      change e.prog.evalInst (immOp .SUB 12 12 1) s10 = _
      rw [minusOne,regs,ptr,portNext a hj]) ⟨rfl,rfl⟩
  let s12 := (put s11 11 (addr (cursor forward (j+1)))).advancePC
  have p12 : At e s12 12 := (p11.write (d := 11) (by decide) _).next
  have c : get s11 11 = addr (cursor forward j) := by
    rw [show get s11 11 = get s10 11 from rfl,regs,count]
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval forward e.prog 11 s11 = s12 from by
      change e.prog.evalInst (immOp (if forward then .ADD else .SUB) 11 11 1) s11 = _
      rw [adjustStep,c,cursorNext forward hj]) ⟨rfl,rfl⟩
  let s13 := (put s12 10 (addr (b0+1))).advancePC
  have p13 : At e s13 13 := (p12.write (d := 10) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval forward e.prog 12 s12 = s13 from by
      change e.prog.evalInst (immOp .ADD 10 10 1) s12 = _
      rw [addImmStep,show get s12 10 = get s10 10 from rfl,regs,tag0,show (1 : BitVec 12).zeroExtend 64 = 1 from rfl,plus]) ⟨rfl,rfl⟩
  let s14 := (put s13 9 (addr (v/256))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 9) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval forward e.prog 13 s13 = s14 from by
      change e.prog.evalInst shrink s13 = _
      rw [shiftStep,show get s13 9 = get s10 9 from rfl,regs,val,shiftOctet hv]) ⟨rfl,rfl⟩
  have ev : eval forward e.prog 14 s14 =
      if v/256 = 0 then s14.advancePC else s14.setPC (s14.pc+(-20)) := by
    change e.prog.evalInst (.cbz .W64 true (r 9) (-20)) s14 = _
    rw [repeatStep,show get s14 9 = addr (v/256) from rfl]
    simp only [hz]
  by_cases zero : v/256 = 0
  · rw [ite_eq_left zero] at ev ⊢
    have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl ev ⟨rfl,rfl⟩
    exact ⟨s14.advancePC,p14.next,rfl,rfl,rfl,rfl,st,
      fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w9) w10) w11) w12) w13) w14⟩
  · rw [ite_eq_right zero] at ev ⊢
    have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl ev ⟨rfl,rfl⟩
    exact ⟨(s14.setPC (s14.pc+(-20))),p14.movePc (j := 9) (-20) (by decide),rfl,rfl,rfl,rfl,st,
      fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w9) w10) w11) w12) w13) w14⟩

end Lantern.Proofs.ARM64.RlpHeader
