import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Digit

namespace Lantern.Proofs.ARM64.lantern_e1_qty

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (a : Args) (j v : Nat) :=
  [quietEvent e 3] ++ digitHigh e a j (nibble v) ++
    [quietEvent e 9,quietEvent e 10,quietEvent e 11,quietEvent e 12]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 3) {j v : Nat} (hj : j < 16) (hv : v < 2^64)
    (val : get s 9 = addr v) (count : get s 11 = addr (cursor j))
    (ptr : get s 12 = addr (port a j))
    (fr : Framed m a s.mem.read8) :
    ∃ t, At e t (if v/16 = 0 then 13 else 3) ∧
      get t 9 = addr (v/16) ∧ get t 11 = addr (cursor (j+1)) ∧
      get t 12 = addr (port a (j+1)) ∧
      ByteStore s.mem.read8 t.mem.read8 (port a j) (UInt8.ofNat (digit v)) ∧
      Fragment e s t (roundEvents e a j v) := by
  have hz : addr (v/16) = 0 ↔ v/16 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  let u := (put s 10 (get s 9 &&& 15)).advancePC
  have pu : At e u 4 := (pos.write (d := 10) (by decide) _).next
  have wm := quietStep (i := ⟨3,by decide⟩) ha pos.frame pos.pc rfl rfl
    (show eval e.prog 3 s = u from rfl) ⟨rfl,rfl⟩
  have part : get u 10 = nibble v := by
    change get s 9 &&& 15 = _
    rw [val];rfl
  obtain ⟨s9,p9,src,cur,out,st,w⟩ :=
    emitHigh (k := j) he ha pu (by omega) (encode v hv) part ptr fr
  have addr9 : get s9 12 = addr (port a j) := out.trans ptr
  have count9 : get s9 11 = addr (cursor j) := cur.trans count
  have val9 : get s9 9 = addr v := src.trans val
  let s10 := (put s9 12 (addr (port a (j+1)))).advancePC
  have p10 : At e s10 10 := (p9.write (d := 12) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval e.prog 9 s9 = s10 from by
      change e.prog.evalInst (immOp .SUB 12 12 1) s9 = _
      rw [minusOne,addr9,portNext a (by omega)]) ⟨rfl,rfl⟩
  let s11 := (put s10 11 (addr (cursor (j+1)))).advancePC
  have p11 : At e s11 11 := (p10.write (d := 11) (by decide) _).next
  have c : get s10 11 = addr (cursor j) := by
    rw [show get s10 11 = get s9 11 from rfl,count9]
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval e.prog 10 s10 = s11 from by
      change e.prog.evalInst (immOp .ADD 11 11 1) s10 = _
      rw [addImmStep,c,show (1:BitVec 12).zeroExtend 64 = 1 from rfl,cursorNext j]) ⟨rfl,rfl⟩
  let s12 := (put s11 9 (addr (v/16))).advancePC
  have p12 : At e s12 12 := (p11.write (d := 9) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval e.prog 11 s11 = s12 from by
      change e.prog.evalInst shrink s11 = _
      rw [shiftStep,show get s11 9 = get s9 9 from rfl,val9,shiftOctet hv]) ⟨rfl,rfl⟩
  have ev : eval e.prog 12 s12 =
      if v/16 = 0 then s12.advancePC else s12.setPC (s12.pc+(-36)) := by
    change e.prog.evalInst (.cbz .W64 true (r 9) (-36)) s12 = _
    rw [repeatStep,show get s12 9 = addr (v/16) from rfl]
    simp only [hz]
  by_cases zero : v/16 = 0
  · rw [ite_eq_left zero] at ev ⊢
    have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (wm) w) w9) w10) w11) w12
    exact ⟨s12.advancePC,p12.next,rfl,rfl,rfl,st,by
      simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩
  · rw [ite_eq_right zero] at ev ⊢
    have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (wm) w) w9) w10) w11) w12
    exact ⟨(s12.setPC (s12.pc+(-36))),p12.movePc (j := 3) (-36) (by decide),rfl,rfl,rfl,st,by
      simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩


end Lantern.Proofs.ARM64.lantern_e1_qty
