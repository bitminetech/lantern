import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Spread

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

def scanPC (v : Nat) := if v < 256 then 12 else 17
def width (v : Nat) := if v < 256 then 1 else byteLength v

def scanEvents (e : Env) (a : Args) (v : Nat) : Nat → List Event
  | 0 => [readEvent e 5 a.view,quietEvent e 6,quietEvent e 7]
  | j+1 => [readEvent e 5 (a.view+(j+1)),quietEvent e 6,quietEvent e 7,quietEvent e 8] ++
    if v < 256^(j+1) then [quietEvent e 9,quietEvent e 10,quietEvent e 11] ++ scanEvents e a v j else []

theorem scan (he : Entry m a) (ha : admitted e m a) (v : Nat) (hv : value m a = v)
    (j : Nat) (hj : j < 32) (bound : v < 256^(j+1))
    (pos : At e s 5) (input : get s 13 = addr (a.view+j)) (len : get s 14 = addr (j+1))
    (base : get s 0 = addr a.view) (tag0 : get s 10 = 128)
    (count : get s 11 = 1) (out : get s 12 = addr (port a 0))
    (fr : Framed m a s.mem.read8) :
    ∃ t, At e t (scanPC v) ∧
      (v < 256 → get t 9 = addr v) ∧ get t 14 = addr (width v) ∧
      get t 0 = addr a.view ∧ get t 10 = 128 ∧ get t 11 = 1 ∧ get t 12 = addr (port a 0) ∧
      Framed m a t.mem.read8 ∧ Fragment e s t (scanEvents e a v j) := by
  induction j generalizing s with
  | zero =>
    obtain ⟨p1,w0⟩ := takeByte (i := ⟨5,by decide⟩) he ha pos rfl hj input fr
    let s1 := (put s 9 (addr (digit (value m a) (0)))).advancePC
    have small : v < 256 := bound
    have d : digit (value m a) 0 = v := by rw [hv,top bound];simp
    have eq : addr (0+1) = 1 := rfl
    let s2 := (s1.setPState (AddWithCarry64 (get s1 14) (~~~1) true).2).advancePC
    have p2 : At e s2 7 := (p1.flags _).next
    have w1 := quietStep (i := ⟨6,by decide⟩) ha p1.frame p1.pc rfl rfl
      (show eval e.prog 6 s1 = s2 from by
        change e.prog.evalInst checkOne s1 = _
        simp [checkOne,Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64,s2]
        <;> rfl) ⟨rfl,rfl⟩
    have ev : eval e.prog 7 s2 = if get s 14 = 1 then s2.setPC (s2.pc+20) else s2.advancePC := by
      change (if ConditionHolds .EQ (AddWithCarry64 (get s 14) (~~~1) true).2 then _ else _) = _
      have hz : get s 14 - 1 = 0 ↔ get s 14 = 1 := by bv_omega
      simp only [ConditionHolds,subZ,beq_iff_eq,hz]
    rw [len,ite_eq_left eq] at ev
    have w2 := quietStep (i := ⟨7,by decide⟩) ha p2.frame p2.pc rfl rfl ev ⟨rfl,rfl⟩
    rw [scanPC,width,ite_eq_left small,ite_eq_left small,scanEvents]
    exact ⟨_,p2.movePc (j := 12) 20 (by decide),fun _ => congrArg addr d,len,base,tag0,count,out,fr,
      fragmentAppend (fragmentAppend w0 w1) w2⟩
  | succ j ih =>
    obtain ⟨p1,w0⟩ := takeByte (i := ⟨5,by decide⟩) he ha pos rfl hj input fr
    let s1 := (put s 9 (addr (digit (value m a) (j+1)))).advancePC
    have eq : addr (j+1+1) ≠ 1 := by
      intro h
      have hb := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hb
      change _ = 1 at hb
      omega
    let s2 := (s1.setPState (AddWithCarry64 (get s1 14) (~~~1) true).2).advancePC
    have p2 : At e s2 7 := (p1.flags _).next
    have w1 := quietStep (i := ⟨6,by decide⟩) ha p1.frame p1.pc rfl rfl
      (show eval e.prog 6 s1 = s2 from by
        change e.prog.evalInst checkOne s1 = _
        simp [checkOne,Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64,s2]
        <;> rfl) ⟨rfl,rfl⟩
    have ev : eval e.prog 7 s2 = if get s 14 = 1 then s2.setPC (s2.pc+20) else s2.advancePC := by
      change (if ConditionHolds .EQ (AddWithCarry64 (get s 14) (~~~1) true).2 then _ else _) = _
      have hz : get s 14 - 1 = 0 ↔ get s 14 = 1 := by bv_omega
      simp only [ConditionHolds,subZ,beq_iff_eq,hz]
    rw [len,ite_eq_right eq] at ev
    have w2 := quietStep (i := ⟨7,by decide⟩) ha p2.frame p2.pc rfl rfl ev ⟨rfl,rfl⟩
    let s3 := s2.advancePC
    have p3 : At e s3 8 := p2.next
    have hz : get s3 9 = 0 ↔ v < 256^(j+1) := by
      change addr (digit (value m a) (j+1)) = 0 ↔ _
      rw [hv,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := digitLt v (j+1);omega)]
      exact digitZero bound
    have ev3 : eval e.prog 8 s3 =
        if v < 256^(j+1) then s3.advancePC else s3.setPC (s3.pc+36) := by
      have step (q : State) : e.prog.evalInst (.cbz .W64 true (r 9) 36) q =
          if get q 9 = 0 then q.advancePC else q.setPC (q.pc+36) := by
        by_cases h : get q 9 = 0 <;>
          simp [Program.evalInst,execInstWithSvc,State.readReg,h,show q.readReg64 (r 9) = get q 9 from rfl]
      change e.prog.evalInst (.cbz .W64 true (r 9) 36) s3 = _
      rw [step];simp only [hz]
    rw [scanEvents]
    by_cases z : v < 256^(j+1)
    · have dec1 : addr (a.view+(j+1))-1 = addr (a.view+j) := by
        rw [← Nat.add_assoc,show addr (a.view+j+1) = addr (a.view+j)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      have dec2 : addr (j+1+1)-1 = addr (j+1) := by
        rw [show addr (j+1+1) = addr (j+1)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      rw [ite_eq_left z] at ev3 ⊢
      have w3 := quietStep (i := ⟨8,by decide⟩) ha p3.frame p3.pc rfl rfl ev3 ⟨rfl,rfl⟩
      let s4 := s3.advancePC
      have p4 : At e s4 9 := p3.next
      let s5 := (put s4 13 (addr (a.view+j))).advancePC
      have p5 : At e s5 10 := (p4.write (d := 13) (by decide) _).next
      have w4 := quietStep (i := ⟨9,by decide⟩) ha p4.frame p4.pc rfl rfl
        (show eval e.prog 9 s4 = s5 from by
          change e.prog.evalInst (immOp .SUB 13 13 1) s4 = _
          rw [minusOne,show get s4 13 = get s 13 from rfl,input,dec1]) ⟨rfl,rfl⟩
      let s6 := (put s5 14 (addr (j+1))).advancePC
      have p6 : At e s6 11 := (p5.write (d := 14) (by decide) _).next
      have w5 := quietStep (i := ⟨10,by decide⟩) ha p5.frame p5.pc rfl rfl
        (show eval e.prog 10 s5 = s6 from by
          change e.prog.evalInst (immOp .SUB 14 14 1) s5 = _
          rw [minusOne,show get s5 14 = get s 14 from rfl,len,dec2]) ⟨rfl,rfl⟩
      have w6 := quietStep (i := ⟨11,by decide⟩) ha p6.frame p6.pc rfl rfl
        (show eval e.prog 11 s6 = s6.setPC (s6.pc+(-24)) from rfl) ⟨rfl,rfl⟩
      obtain ⟨t,P,D,L,A,T,C,O,F,W⟩ := ih (by omega) z (p6.movePc (j := 5) (-24) (by decide)) rfl rfl base tag0 count out fr
      have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) W
      exact ⟨t,P,D,L,A,T,C,O,F,all⟩
    · have high : ¬v < 256 := by
        have h : 256^1 ≤ 256^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.pow_one] at h
        omega
      have w := byteLength_eq_of_bounds (Nat.le_of_not_gt z) bound
      rw [scanPC,width,ite_eq_right high,ite_eq_right high,w]
      rw [ite_eq_right z] at ev3 ⊢
      have w3 := quietStep (i := ⟨8,by decide⟩) ha p3.frame p3.pc rfl rfl ev3 ⟨rfl,rfl⟩
      have all := fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3
      exact ⟨_,p3.movePc (j := 17) 36 (by decide),fun h => (high h).elim,len,base,tag0,count,out,fr,all⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256
