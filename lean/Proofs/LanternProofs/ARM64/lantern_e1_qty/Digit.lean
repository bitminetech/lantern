import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Setup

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

def ascii (x : Lantern.Reference.Address) := (if x.toNat < 10 then x else x+39) + 48
def nibble (v : Nat) := addr v &&& 15

theorem encode (v : Nat) (hv : v < 2^64) : ascii (nibble v) = addr (digit v) := by
  have low : nibble v = addr (v%16) := by
    change addr v &&& (15#64) = _
    rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change v &&& 15 = v % 16
    exact Nat.and_two_pow_sub_one_eq_mod v 4
  rw [ascii,low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),digit]
  split <;> simp only [BitVec.ofNat_add] <;> rfl

def digitHigh (e : Env) (a : Args) (k : Nat) (v : Lantern.Reference.Address) :=
  [quietEvent e 4,quietEvent e 5] ++ (if v.toNat < 10 then [] else [quietEvent e 6]) ++
    [quietEvent e 7,byteEvent e 8 (port a k)]

theorem emitHigh (he : Entry m a) (ha : admitted e m a) (ps : At e s 4)
    {k : Nat} {v : Lantern.Reference.Address} {code : Nat} (hk : k ≤ 17) (enc : ascii v = addr code)
    (value : get s 10 = v) (out : get s 12 = addr (port a k))
    (_fr : Framed m a s.mem.read8)  :
    ∃ t, At e t 9 ∧
      get t 9 = get s 9 ∧ get t 11 = get s 11 ∧ get t 12 = get s 12 ∧
      ByteStore s.mem.read8 t.mem.read8 (port a k) (UInt8.ofNat code) ∧
      Fragment e s t (digitHigh e a k v) := by
  let u := (s.setPState (AddWithCarry64 (get s 10) (~~~10) true).2).advancePC
  have pu : At e u 5 := (ps.flags _).next
  have w0 := quietStep (i := ⟨4,by decide⟩) ha ps.frame ps.pc rfl rfl
    (show eval e.prog 4 s = u from checkStep ..) ⟨rfl,rfl⟩
  have ev : eval e.prog 5 u = if v.toNat < 10 then u.setPC (u.pc+8) else u.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (get s 10) (~~~10) true).2 then _ else _) = _
    simp only [ConditionHolds,subC,value,show (10#64).toNat = 10 from rfl]
    simp [Nat.not_le]
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := u.setPC (u.pc+8)
    have pq : At e q 7 := pu.movePc (j := 7) 8 (by decide)
    have w1 := quietStep (i := ⟨5,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let g := (put q 10 (get q 10+48)).advancePC
    have pg : At e g 8 := (pq.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨7,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 7 q = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨8,by decide⟩) he ha pg 10 rfl  hk out (val.trans enc)
    rw [digitHigh,ite_eq_left small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w3) w4
    exact ⟨h,ph,regs 9,regs 11,regs 12,st,all⟩
  · rw [ite_eq_right small] at ev
    let q := u.advancePC
    have pq : At e q 6 := pu.next
    have w1 := quietStep (i := ⟨5,by decide⟩) ha pu.frame pu.pc rfl rfl ev ⟨rfl,rfl⟩
    let y := (put q 10 (get q 10+39)).advancePC
    have py : At e y 7 := (pq.write (d := 10) (by decide) _).next
    have w2 := quietStep (i := ⟨6,by decide⟩) ha pq.frame pq.pc rfl rfl
      (show eval e.prog 6 q = y from by
        change e.prog.evalInst (immOp .ADD 10 10 39) q = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    let g := (put y 10 (get y 10+48)).advancePC
    have pg : At e g 8 := (py.write (d := 10) (by decide) _).next
    have w3 := quietStep (i := ⟨7,by decide⟩) ha py.frame py.pc rfl rfl
      (show eval e.prog 7 y = g from by
        change e.prog.evalInst (immOp .ADD 10 10 48) y = _
        rw [addImmStep];rfl) ⟨rfl,rfl⟩
    have val : get g 10 = ascii v := by
      change get s 10+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte (i := ⟨8,by decide⟩) he ha pg 10 rfl  hk out (val.trans enc)
    rw [digitHigh,ite_eq_right small]
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4
    exact ⟨h,ph,regs 9,regs 11,regs 12,st,all⟩

end Lantern.Proofs.ARM64.lantern_e1_qty
