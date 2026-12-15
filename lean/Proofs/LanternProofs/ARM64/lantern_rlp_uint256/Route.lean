import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Scan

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

def routeEvents (e : Env) (v : Nat) :=
  if v < 256 then [quietEvent e 12,quietEvent e 13] ++
    (if v < 128 then (if v = 0 then [quietEvent e 14] else [quietEvent e 14,quietEvent e 15,quietEvent e 16]) else []) else []

theorem zeroStep (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 9) 48) s =
      (if get s 9 = 0 then s.setPC (s.pc+48) else s.advancePC) := by
  by_cases h : get s 9 = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,show s.readReg64 (r 9) = get s 9 from rfl]

theorem copyStep (p : Program) (s : State) :
    p.evalInst (regOp .ADD (r 10) (r 9) .xzr) s = (put s 10 (get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,AddWithCarry64]
  <;> rfl

theorem route (ha : admitted e m a) (v : Nat) (pos : At e s (scanPC v))
    (smallVal : v < 256 → get s 9 = addr v) (len : get s 14 = addr (width v))
    (base : get s 0 = addr a.view) (tag0 : get s 10 = 128)
    (count : get s 11 = 1) (out : get s 12 = addr (port a 0))
    (fr : Framed m a s.mem.read8) :
    ∃ t, At e t (if v < 128 then 26 else 17) ∧
      get t 14 = addr (width v) ∧ get t 0 = addr a.view ∧
      get t 10 = addr (if v < 128 then lowTag v else 128) ∧ get t 11 = 1 ∧
      get t 12 = addr (port a 0) ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (routeEvents e v) := by
  unfold scanPC at pos
  unfold routeEvents
  by_cases small : v < 256
  case neg =>
    have h : ¬v < 128 := by omega
    rw [ite_eq_right small] at pos ⊢
    rw [ite_eq_right h,ite_eq_right h]
    exact ⟨s,pos,len,base,tag0,count,out,fr,fragmentEmpty e s⟩
  rw [ite_eq_left small] at pos ⊢
  have val := smallVal small
  have hz : get s 9 = 0 ↔ v = 0 := by
    rw [val,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  let s1 := (s.setPState (AddWithCarry64 (get s 9) (~~~128) true).2).advancePC
  have p1 : At e s1 13 := (pos.flags _).next
  have w0 := quietStep (i := ⟨12,by decide⟩) ha pos.frame pos.pc rfl rfl
    (show eval e.prog 12 s = s1 from checkStep _ _) ⟨rfl,rfl⟩
  have h1 : s1.pstate.c = true ↔ 128 ≤ v := by
    change (AddWithCarry64 (get s 9) (~~~(128:Word)) true).2.c = true ↔ _
    rw [val,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have ev : eval e.prog 13 s1 = if 128 ≤ v then s1.setPC (s1.pc+16) else s1.advancePC := by
    change e.prog.evalInst (.bCond .CS 16) s1 = _
    rw [longStep];simp only [h1]
  by_cases h : v < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s2 := s1.advancePC
    have p2 : At e s2 14 := p1.next
    have w1 := quietStep (i := ⟨13,by decide⟩) ha p1.frame p1.pc rfl rfl ev ⟨rfl,rfl⟩
    have ev2 : eval e.prog 14 s2 = if v = 0 then s2.setPC (s2.pc+48) else s2.advancePC := by
      change e.prog.evalInst (.cbz .W64 false (r 9) 48) s2 = _
      rw [zeroStep,show get s2 9 = get s 9 from rfl];simp only [hz]
    unfold lowTag
    by_cases z : v = 0
    · rw [ite_eq_left z] at ev2
      rw [ite_eq_left z,ite_eq_left z]
      have w2 := quietStep (i := ⟨14,by decide⟩) ha p2.frame p2.pc rfl rfl ev2 ⟨rfl,rfl⟩
      exact ⟨_,p2.movePc (j := 26) 48 (by decide),len,base,tag0,count,out,fr,fragmentAppend (fragmentAppend w0 w1) w2⟩
    · rw [ite_eq_right z] at ev2
      rw [ite_eq_right z,ite_eq_right z]
      let s3 := s2.advancePC
      have p3 : At e s3 15 := p2.next
      have w2 := quietStep (i := ⟨14,by decide⟩) ha p2.frame p2.pc rfl rfl ev2 ⟨rfl,rfl⟩
      let s4 := (put s3 10 (get s3 9)).advancePC
      have p4 : At e s4 16 := (p3.write (d := 10) (by decide) _).next
      have w3 := quietStep (i := ⟨15,by decide⟩) ha p3.frame p3.pc rfl rfl
        (show eval e.prog 15 s3 = s4 from copyStep _ _) ⟨rfl,rfl⟩
      have w4 := quietStep (i := ⟨16,by decide⟩) ha p4.frame p4.pc rfl rfl
        (show eval e.prog 16 s4 = s4.setPC (s4.pc+40) from rfl) ⟨rfl,rfl⟩
      have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4
      exact ⟨_,p4.movePc (j := 26) 40 (by decide),len,base,val,count,out,fr,all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    have w1 := quietStep (i := ⟨13,by decide⟩) ha p1.frame p1.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend w0 w1
    exact ⟨_,p1.movePc (j := 17) 16 (by decide),len,base,tag0,count,out,fr,all⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256
