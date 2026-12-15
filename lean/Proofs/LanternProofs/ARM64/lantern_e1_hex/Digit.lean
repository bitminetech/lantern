import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Read

namespace Lantern.Proofs.ARM64.lantern_e1_hex

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def digitHigh (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 6,quietEvent e 7] ++ (if v.toNat < 10 then [] else [quietEvent e 8]) ++
    [quietEvent e 9,byteEvent e 10 (a.out+k),quietEvent e 11]

theorem emitHigh (he : Entry m a) (ha : admitted e m a) (ps : At e s 6)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s 10 = v) (out : get s 12 = addr (a.out+k))
    (fr : Framed m a s.mem.read8)  :
    ∃ t, At e t 12 ∧ get t 12 = addr (a.out+(k+1)) ∧
      get t 9 = get s 9 ∧ get t 13 = get s 13 ∧ get t 14 = get s 14 ∧
      ByteStore s.mem.read8 t.mem.read8 (a.out+k) (ascii v) ∧
      Framed m a t.mem.read8 ∧ Fragment e s t (digitHigh e a k v) := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  let u := (s.setPState (AddWithCarry64 (get s 10) (~~~10) true).2).advancePC
  have pu : At e u 7 := (ps.flags _).next
  have w0 := quietStep (i := ⟨6,by decide⟩) ha ps.frame ps.pc rfl rfl
    (show eval e.prog 6 s = u from checkStep ..) ⟨rfl,rfl⟩
  have ev : eval e.prog 7 u = if v.toNat < 10 then u.setPC (u.pc+8) else u.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (get s 10) (~~~10) true).2 then _ else _) = _
    simp only [ConditionHolds,subC,value,show (10#64).toNat = 10 from rfl]
    simp [Nat.not_le]
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := u.setPC (u.pc+8)
    have pq : At e q 9 := pu.movePc (j := 9) 8 (by decide)
    have w1 := quietStep (i := ⟨7,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let g := (put q 10 (get q 10+48)).advancePC
    have pg : At e g 10 := (pq.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨9,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 9 q = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨10,by decide⟩) he ha pg 10 rfl  hk out val
    let t := (put h 12 (get h 12+1)).advancePC
    have pt : At e t 12 := (ph.write (d := 12) (by decide) _).next
    have w5 := quietStep (i := ⟨11,by decide⟩) ha ph.frame ph.pc rfl rfl
      (show eval e.prog 11 h = t from by
        change e.prog.evalInst (immOp .ADD 12 12 1) h = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have ptr : get t 12 = addr (a.out+(k+1)) := by
      change get h 12+1 = _
      rw [regs,show get g 12 = get s 12 from rfl,out,plus]
    rw [digitHigh,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w3) w4) w5
    exact ⟨t,pt,ptr,regs 9,regs 13,regs 14,st,st.frame he hk fr,all⟩
  · rw [ite_eq_right small] at ev
    let q := u.advancePC
    have pq : At e q 8 := pu.next
    have w1 := quietStep (i := ⟨7,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let y := (put q 10 (get q 10+39)).advancePC
    have py : At e y 9 := (pq.write (d := 10) (by decide) _).next
    have w2 := quietStep (i := ⟨8,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 8 q = y from by
        change e.prog.evalInst (immOp .ADD 10 10 39) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    let g := (put y 10 (get y 10+48)).advancePC
    have pg : At e g 10 := (py.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨9,by decide⟩) ha py.frame py.pc rfl rfl
      (show eval e.prog 9 y = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) y = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨10,by decide⟩) he ha pg 10 rfl  hk out val
    let t := (put h 12 (get h 12+1)).advancePC
    have pt : At e t 12 := (ph.write (d := 12) (by decide) _).next
    have w5 := quietStep (i := ⟨11,by decide⟩) ha ph.frame ph.pc rfl rfl
      (show eval e.prog 11 h = t from by
        change e.prog.evalInst (immOp .ADD 12 12 1) h = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have ptr : get t 12 = addr (a.out+(k+1)) := by
      change get h 12+1 = _
      rw [regs,show get g 12 = get s 12 from rfl,out,plus]
    rw [digitHigh,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5
    exact ⟨t,pt,ptr,regs 9,regs 13,regs 14,st,st.frame he hk fr,all⟩

def digitLow (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 13,quietEvent e 14] ++ (if v.toNat < 10 then [] else [quietEvent e 15]) ++
    [quietEvent e 16,byteEvent e 17 (a.out+k),quietEvent e 18]

theorem emitLow (he : Entry m a) (ha : admitted e m a) (ps : At e s 13)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s 10 = v) (out : get s 12 = addr (a.out+k))
    (fr : Framed m a s.mem.read8)  :
    ∃ t, At e t 19 ∧ get t 12 = addr (a.out+(k+1)) ∧
      get t 9 = get s 9 ∧ get t 13 = get s 13 ∧ get t 14 = get s 14 ∧
      ByteStore s.mem.read8 t.mem.read8 (a.out+k) (ascii v) ∧
      Framed m a t.mem.read8 ∧ Fragment e s t (digitLow e a k v) := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  let u := (s.setPState (AddWithCarry64 (get s 10) (~~~10) true).2).advancePC
  have pu : At e u 14 := (ps.flags _).next
  have w0 := quietStep (i := ⟨13,by decide⟩) ha ps.frame ps.pc rfl rfl
    (show eval e.prog 13 s = u from checkStep ..) ⟨rfl,rfl⟩
  have ev : eval e.prog 14 u = if v.toNat < 10 then u.setPC (u.pc+8) else u.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (get s 10) (~~~10) true).2 then _ else _) = _
    simp only [ConditionHolds,subC,value,show (10#64).toNat = 10 from rfl]
    simp [Nat.not_le]
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := u.setPC (u.pc+8)
    have pq : At e q 16 := pu.movePc (j := 16) 8 (by decide)
    have w1 := quietStep (i := ⟨14,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let g := (put q 10 (get q 10+48)).advancePC
    have pg : At e g 17 := (pq.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨16,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 16 q = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨17,by decide⟩) he ha pg 10 rfl  hk out val
    let t := (put h 12 (get h 12+1)).advancePC
    have pt : At e t 19 := (ph.write (d := 12) (by decide) _).next
    have w5 := quietStep (i := ⟨18,by decide⟩) ha ph.frame ph.pc rfl rfl
      (show eval e.prog 18 h = t from by
        change e.prog.evalInst (immOp .ADD 12 12 1) h = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have ptr : get t 12 = addr (a.out+(k+1)) := by
      change get h 12+1 = _
      rw [regs,show get g 12 = get s 12 from rfl,out,plus]
    rw [digitLow,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w3) w4) w5
    exact ⟨t,pt,ptr,regs 9,regs 13,regs 14,st,st.frame he hk fr,all⟩
  · rw [ite_eq_right small] at ev
    let q := u.advancePC
    have pq : At e q 15 := pu.next
    have w1 := quietStep (i := ⟨14,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let y := (put q 10 (get q 10+39)).advancePC
    have py : At e y 16 := (pq.write (d := 10) (by decide) _).next
    have w2 := quietStep (i := ⟨15,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 15 q = y from by
        change e.prog.evalInst (immOp .ADD 10 10 39) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    let g := (put y 10 (get y 10+48)).advancePC
    have pg : At e g 17 := (py.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨16,by decide⟩) ha py.frame py.pc rfl rfl
      (show eval e.prog 16 y = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) y = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨17,by decide⟩) he ha pg 10 rfl  hk out val
    let t := (put h 12 (get h 12+1)).advancePC
    have pt : At e t 19 := (ph.write (d := 12) (by decide) _).next
    have w5 := quietStep (i := ⟨18,by decide⟩) ha ph.frame ph.pc rfl rfl
      (show eval e.prog 18 h = t from by
        change e.prog.evalInst (immOp .ADD 12 12 1) h = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have ptr : get t 12 = addr (a.out+(k+1)) := by
      change get h 12+1 = _
      rw [regs,show get g 12 = get s 12 from rfl,out,plus]
    rw [digitLow,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5
    exact ⟨t,pt,ptr,regs 9,regs 13,regs 14,st,st.frame he hk fr,all⟩

end Lantern.Proofs.ARM64.lantern_e1_hex
