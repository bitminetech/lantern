import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Read

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (a : Args) (j : Nat) :=
  [readEvent e 18 (a.view+j),byteEvent e 19 (port a j),
    quietEvent e 20,quietEvent e 21,quietEvent e 22,quietEvent e 23,quietEvent e 24,quietEvent e 25]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 18) {j k b0 : Nat} (hj : j+k < 32)
    (input : get s 13 = addr (a.view+j)) (len : get s 14 = addr (k+1))
    (tag0 : get s 10 = addr b0) (count : get s 11 = addr (cursor j))
    (ptr : get s 12 = addr (port a j)) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t (if k = 0 then 26 else 18) ∧
      get t 13 = addr (a.view+(j+1)) ∧ get t 14 = addr k ∧
      get t 10 = addr (b0+1) ∧ get t 11 = addr (cursor (j+1)) ∧
      get t 12 = addr (port a (j+1)) ∧
      ByteStore s.mem.read8 t.mem.read8 (port a j) (UInt8.ofNat (value m a / 256^j)) ∧
      Fragment e s t (roundEvents e a j) := by
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  have eq : UInt8.ofNat (digit (value m a) j) = UInt8.ofNat (value m a / 256^j) := by
    apply UInt8.toNat_inj.mp
    simp [digit]
  rw [← eq]
  obtain ⟨p1,w0⟩ := takeByte (i := ⟨18,by decide⟩) he ha pos rfl (by omega) input fr
  let s1 := (put s 9 (addr (digit (value m a) j))).advancePC
  obtain ⟨s2,p2,regs,st,w1⟩ := saveByte (i := ⟨19,by decide⟩) (j := j) (v := digit (value m a) j) he ha p1 9 rfl (by omega) ptr rfl
  have ptr2 : get s2 12 = addr (port a j) := (regs 12).trans ptr
  have count2 : get s2 11 = addr (cursor j) := (regs 11).trans count
  have tag02 : get s2 10 = addr b0 := (regs 10).trans tag0
  have input2 : get s2 13 = addr (a.view+j) := (regs 13).trans input
  have len2 : get s2 14 = addr (k+1) := (regs 14).trans len
  let s3 := (put s2 12 (addr (port a (j+1)))).advancePC
  have p3 : At e s3 21 := (p2.write (d := 12) (by decide) _).next
  have w2 := quietStep (i := ⟨20,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 20 s2 = s3 from by
      change e.prog.evalInst (immOp .SUB 12 12 1) s2 = _
      rw [minusOne,ptr2,portNext a (by omega : j < 32)]) ⟨rfl,rfl⟩
  let s4 := (put s3 11 (addr (cursor (j+1)))).advancePC
  have p4 : At e s4 22 := (p3.write (d := 11) (by decide) _).next
  have w3 := quietStep (i := ⟨21,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 21 s3 = s4 from by
      change e.prog.evalInst (immOp .ADD 11 11 1) s3 = _
      rw [addImmStep,show (1:BitVec 12).zeroExtend 64 = 1 from rfl,show get s3 11 = get s2 11 from rfl,count2,cursorNext j]) ⟨rfl,rfl⟩
  let s5 := (put s4 10 (addr (b0+1))).advancePC
  have p5 : At e s5 23 := (p4.write (d := 10) (by decide) _).next
  have w4 := quietStep (i := ⟨22,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval e.prog 22 s4 = s5 from by
      change e.prog.evalInst (immOp .ADD 10 10 1) s4 = _
      rw [addImmStep,show (1:BitVec 12).zeroExtend 64 = 1 from rfl,show get s4 10 = get s2 10 from rfl,tag02,plus]) ⟨rfl,rfl⟩
  let s6 := (put s5 13 (addr (a.view+(j+1)))).advancePC
  have p6 : At e s6 24 := (p5.write (d := 13) (by decide) _).next
  have w5 := quietStep (i := ⟨23,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval e.prog 23 s5 = s6 from by
      change e.prog.evalInst (immOp .ADD 13 13 1) s5 = _
      rw [addImmStep,show (1:BitVec 12).zeroExtend 64 = 1 from rfl,show get s5 13 = get s2 13 from rfl,input2,inc]) ⟨rfl,rfl⟩
  let s7 := (put s6 14 (addr k)).advancePC
  have p7 : At e s7 25 := (p6.write (d := 14) (by decide) _).next
  have w6 := quietStep (i := ⟨24,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval e.prog 24 s6 = s7 from by
      change e.prog.evalInst (immOp .SUB 14 14 1) s6 = _
      rw [minusOne,show get s6 14 = get s2 14 from rfl,len2,dec]) ⟨rfl,rfl⟩
  have ev : eval e.prog 25 s7 =
      if k = 0 then s7.advancePC else s7.setPC (s7.pc+(-28)) := by
    change e.prog.evalInst (.cbz .W64 true (r 14) (-28)) s7 = _
    have step (q : State) : e.prog.evalInst (.cbz .W64 true (r 14) (-28)) q =
        if get q 14 = 0 then q.advancePC else q.setPC (q.pc+(-28)) := by
      by_cases h : get q 14 = 0 <;>
        simp [Program.evalInst,execInstWithSvc,State.readReg,h,show q.readReg64 (r 14) = get q 14 from rfl]
    rw [step,show get s7 14 = addr k from rfl]
    simp only [hz]
  by_cases h : k = 0
  · rw [ite_eq_left h] at ev ⊢
    have w7 := quietStep (i := ⟨25,by decide⟩) ha p7.frame p7.pc rfl rfl ev ⟨rfl,rfl⟩
    exact ⟨_,p7.next,rfl,rfl,rfl,rfl,rfl,st,
      fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7⟩
  · rw [ite_eq_right h] at ev ⊢
    have w7 := quietStep (i := ⟨25,by decide⟩) ha p7.frame p7.pc rfl rfl ev ⟨rfl,rfl⟩
    exact ⟨_,p7.movePc (j := 18) (-28) (by decide),rfl,rfl,rfl,rfl,rfl,st,
      fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256
