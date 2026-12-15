import LanternProofs.RlpUintStores
import LanternProofs.ARM64.lantern_rlp_uint.Spread

namespace Lantern.Proofs.ARM64.lantern_rlp_uint

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

theorem zeroStep (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 9) 36) s =
      (if get s 9 = 0 then s.setPC (s.pc+36) else s.advancePC) := by
  by_cases h : get s 9 = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,show s.readReg64 (r 9) = get s 9 from rfl]

theorem copyStep (p : Program) (s : State) :
    p.evalInst (regOp .ADD (r 10) (r 9) .xzr) s = (put s 10 (get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,AddWithCarry64]
  <;> rfl

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [readEvent e 0 a.view,quietEvent e 1,quietEvent e 2,quietEvent e 3,quietEvent e 4,
    quietEvent e 5] ++ if v < 128 then (if v = 0 then [quietEvent e 6] else [quietEvent e 6,quietEvent e 7,quietEvent e 8]) else []

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if value m a < 128 then 15 else 9) ∧
      get t 9 = addr (value m a) ∧
      get t 10 = addr (if value m a < 128 then lowTag (value m a) else 128) ∧
      get t 11 = addr (cursor 0) ∧ get t 12 = addr (port a 0) ∧
      Framed m a t.mem.read8 ∧
      Fragment e e.state t (initialEvents e a (value m a)) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have ptr : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  let s1 := (put s0 9 (addr (value m a))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 : Fragment e s0 s1 [readEvent e 0 (a.view+0)] :=
    readWordStep (reg := 9) (off := 0) (i := ⟨0,by decide⟩) ha p0 rfl (ptr) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 0) (by decide) hj)))
  let s2 := (put s1 10 128).advancePC
  have p2 : At e s2 2 := (p1.write (d := 10) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval e.prog 1 s1 = s2 from movZStep _ _ 10 128) ⟨rfl,rfl⟩
  let s3 := (put s2 11 (addr (cursor 0))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 11) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 2 s2 = s3 from movZStep _ _ 11 1) ⟨rfl,rfl⟩
  let s4 := (put s3 12 (addr (port a 0))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 12) (by decide) _).next
  have out : get s3 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 3 s3 = s4 from by
      change e.prog.evalInst (immOp .ADD 12 1 23) s3 = _
      rw [addImmStep,out];unfold s4;rw [show addr (port a 0) = addr a.out + addr 23 from BitVec.ofNat_add ..] <;> rfl) ⟨rfl,rfl⟩
  let s5 := (s4.setPState (AddWithCarry64 (get s4 9) (~~~128) true).2).advancePC
  have p5 : At e s5 5 := (p4.flags _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval e.prog 4 s4 = s5 from checkStep _ _) ⟨rfl,rfl⟩
  have h5 : s5.pstate.c = true ↔ 128 ≤ value m a := by
    change (AddWithCarry64 (addr (value m a)) (~~~(128:Word)) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt m a)];rfl
  have ev : eval e.prog 5 s5 = if 128 ≤ value m a then s5.setPC (s5.pc+16) else s5.advancePC := by
    change e.prog.evalInst (.bCond .CS 16) s5 = _
    rw [longStep];simp only [h5]
  unfold initialEvents
  by_cases h : value m a < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s6 := s5.advancePC
    have p6 : At e s6 6 := p5.next
    have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl ev ⟨rfl,rfl⟩
    have ev6 : eval e.prog 6 s6 =
        if value m a = 0 then s6.setPC (s6.pc+36) else s6.advancePC := by
      change e.prog.evalInst (.cbz .W64 false (r 9) 36) s6 = _
      have hz : get s6 9 = 0 ↔ value m a = 0 := by
        change addr (value m a) = 0 ↔ _
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt m a)]
        rfl
      rw [zeroStep];simp only [hz]
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5
    unfold lowTag
    by_cases z : value m a = 0
    · rw [ite_eq_left z] at ev6
      rw [ite_eq_left z,ite_eq_left z]
      have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl ev6 ⟨rfl,rfl⟩
      exact ⟨_,p6.movePc (j := 15) 36 (by decide),rfl,rfl,rfl,rfl,
        fun q _ => ha.2.memory q,fragmentAppend walked w6⟩
    · rw [ite_eq_right z] at ev6
      rw [ite_eq_right z,ite_eq_right z]
      let s7 := s6.advancePC
      have p7 : At e s7 7 := p6.next
      have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl ev6 ⟨rfl,rfl⟩
      let s8 := (put s7 10 (get s7 9)).advancePC
      have p8 : At e s8 8 := (p7.write (d := 10) (by decide) _).next
      have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
        (show eval e.prog 7 s7 = s8 from copyStep _ _) ⟨rfl,rfl⟩
      have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
        (show eval e.prog 8 s8 = s8.setPC (s8.pc+28) from rfl) ⟨rfl,rfl⟩
      exact ⟨_,p8.movePc (j := 15) 28 (by decide),rfl,rfl,rfl,rfl,fun q _ => ha.2.memory q,
        by have all := fragmentAppend (fragmentAppend (fragmentAppend walked w6) w7) w8;exact all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl ev ⟨rfl,rfl⟩
    exact ⟨_,p5.movePc (j := 9) 16 (by decide),rfl,rfl,rfl,rfl,fun q _ => ha.2.memory q,
      by have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5;exact all⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint
