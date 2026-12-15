import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Digit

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

def roundEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) :=
  [readEvent e 4 (a.view+j),quietEvent e 5] ++ digitHigh e a (2*j) (high (octet m a j)) ++
    [quietEvent e 12] ++ digitLow e a (2*j+1) (low (octet m a j)) ++
    [quietEvent e 19,quietEvent e 20,quietEvent e 21]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 4) {j k : Nat} (hj : j+k < a.count)
    (input : get s 13 = addr (a.view+j)) (len : get s 14 = addr (k+1))
    (ptr : get s 12 = addr (a.out+2*j))
    (old : Done m a s.mem.read8 j) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t (if k = 0 then 22 else 4) ∧
      get t 13 = addr (a.view+(j+1)) ∧ get t 14 = addr k ∧
      get t 12 = addr (a.out+2*(j+1)) ∧
      Done m a t.mem.read8 (j+1) ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (roundEvents e m a j) := by
  have bound := countLt he
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  obtain ⟨p1,w0⟩ := takeByte (i := ⟨4,by decide⟩) he ha pos rfl  (by omega) input fr
  let s1 := (put s 9 (octet m a j)).advancePC
  let s2 := (put s1 10 (high (octet m a j))).advancePC
  have p2 : At e s2 6 := (p1.write (d := 10) (by decide) _).next
  have w1 := quietStep (i := ⟨5,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval e.prog 5 s1 = s2 from shiftStep ..) ⟨rfl,rfl⟩
  obtain ⟨s3,p3,o3,byte3,src3,len3,st1,fr3,w2⟩ :=
    emitHigh (k := 2*j) (v := high (octet m a j)) he ha p2 (by omega) rfl ptr fr
  have byteEq : get s3 9 = octet m a j := byte3
  let s4 := (put s3 10 (low (get s3 9))).advancePC
  have p4 : At e s4 13 := (p3.write (d := 10) (by decide) _).next
  have w3 := quietStep (i := ⟨12,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 12 s3 = s4 from rfl) ⟨rfl,rfl⟩
  have val4 : get s4 10 = low (octet m a j) := congrArg low byteEq
  obtain ⟨s5,p5,o5,_,src5,len5,st2,fr5,w4⟩ :=
    emitLow (k := 2*j+1) he ha p4 (by omega) val4 o3 fr3
  have v5 : get s5 12 = addr (a.out+2*(j+1)) := by rw [o5,show 2*j+1+1 = 2*(j+1) by omega]
  have src : get s5 13 = addr (a.view+j) := src5.trans (src3.trans input)
  have len' : get s5 14 = addr (k+1) := len5.trans (len3.trans len)
  have done := pair he (by omega : j < a.count) old st1 st2
  let s6 := (put s5 13 (addr (a.view+(j+1)))).advancePC
  have p6 : At e s6 20 := (p5.write (d := 13) (by decide) _).next
  have w5 := quietStep (i := ⟨19,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval e.prog 19 s5 = s6 from by
      change e.prog.evalInst (immOp .ADD 13 13 1) s5 = _
      rw [addImmStep,show (1:BitVec 12).zeroExtend 64 = 1 from rfl,src,inc]) ⟨rfl,rfl⟩
  let s7 := (put s6 14 (addr k)).advancePC
  have p7 : At e s7 21 := (p6.write (d := 14) (by decide) _).next
  have w6 := quietStep (i := ⟨20,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval e.prog 20 s6 = s7 from by
      change e.prog.evalInst (immOp .SUB 14 14 1) s6 = _
      rw [minusOne,show get s6 14 = get s5 14 from rfl,len',dec]) ⟨rfl,rfl⟩
  have ev : eval e.prog 21 s7 =
      if k = 0 then s7.advancePC else s7.setPC (s7.pc+(-68)) := by
    change e.prog.evalInst (.cbz .W64 true (r 14) (-68)) s7 = _
    have step (q : State) : e.prog.evalInst (.cbz .W64 true (r 14) (-68)) q =
        if get q 14 = 0 then q.advancePC else q.setPC (q.pc+(-68)) := by
      by_cases h : get q 14 = 0 <;>
        simp [Program.evalInst,execInstWithSvc,State.readReg,h,show q.readReg64 (r 14) = get q 14 from rfl]
    rw [step,show get s7 14 = addr k from rfl]
    simp only [hz]
  by_cases h : k = 0
  · rw [ite_eq_left h] at ev ⊢
    have w7 := quietStep (i := ⟨21,by decide⟩) ha p7.frame p7.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7
    exact ⟨_,p7.next,rfl,rfl,v5,done,fr5,by simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩
  · rw [ite_eq_right h] at ev ⊢
    have w7 := quietStep (i := ⟨21,by decide⟩) ha p7.frame p7.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7
    exact ⟨_,p7.movePc (j := 4) (-68) (by decide),rfl,rfl,v5,done,fr5,by simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩

end Lantern.Proofs.ARM64.lantern_e1_hex
