import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Spread

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [readEvent e 0 a.view,readEvent e 1 (a.view+8),quietEvent e 2,quietEvent e 3,quietEvent e 4,
    quietEvent e 5] ++ if v < 56 then [quietEvent e 6,quietEvent e 7] else [quietEvent e 8]

theorem setup (he : Entry m a) (ha : admitted forward e m a) :
    ∃ t, At e t (if len m a < 56 then 15 else 9) ∧
      get t 9 = addr (len m a) ∧
      get t 10 = addr (base m a + (if len m a < 56 then len m a else 55)) ∧
      get t 11 = addr (cursor forward 0) ∧ get t 12 = addr (port a 0) ∧
      Framed m a t.mem.read8 ∧
      Fragment e e.state t (initialEvents e a (len m a)) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have ptr : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 9 (addr (len m a))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 : Fragment e s0 s1 [readEvent e 0 (a.view+0)] :=
    readWordStep (reg := 9) (off := 0) (i := ⟨0,by decide⟩) ha p0 rfl (ptr) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 0) (by decide) hj)))
  let s2 := (put s1 10 (addr (base m a))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 10) (by decide) _).next
  have w1 : Fragment e s1 s2 [readEvent e 1 (a.view+8)] :=
    readWordStep (reg := 10) (off := 8) (i := ⟨1,by decide⟩) ha p1 rfl (by simp (config := {decide := true}) only [s1,getNext,getFlags,getPutSame,getPutOther,ptr]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 8) (by decide) hj)))
  let s3 := (put s2 11 (addr (cursor forward 0))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 11) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval forward e.prog 2 s2 = s3 from by
      cases forward
      · exact movZStep _ _ 11 23
      · exact movZStep _ _ 11 1) ⟨rfl,rfl⟩
  let s4 := (put s3 12 (addr (port a 0))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 12) (by decide) _).next
  have out : get s3 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList])
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval forward e.prog 3 s3 = s4 from by
      change e.prog.evalInst (immOp .ADD 12 1 23) s3 = _
      rw [addImmStep,out];unfold s4;rw [show addr (port a 0) = addr a.out + addr 23 from BitVec.ofNat_add ..] <;> rfl) ⟨rfl,rfl⟩
  let s5 := (s4.setPState (AddWithCarry64 (get s4 9) (~~~56) true).2).advancePC
  have p5 : At e s5 5 := (p4.flags _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval forward e.prog 4 s4 = s5 from checkStep _ _) ⟨rfl,rfl⟩
  have h5 : s5.pstate.c = true ↔ 56 ≤ len m a := by
    change (AddWithCarry64 (addr (len m a)) (~~~(56:Word)) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lenLt m a)];rfl
  have ev : eval forward e.prog 5 s5 = if 56 ≤ len m a then s5.setPC (s5.pc+12) else s5.advancePC := by
    change e.prog.evalInst (.bCond .CS 12) s5 = _
    rw [longStep];simp only [h5]
  unfold initialEvents
  by_cases h : len m a < 56
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s6 := s5.advancePC
    have p6 : At e s6 6 := p5.next
    have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl ev ⟨rfl,rfl⟩
    let s7 := (put s6 10 (addr (base m a) + addr (len m a))).advancePC
    have p7 : At e s7 7 := (p6.write (d := 10) (by decide) _).next
    let s15 := s7.setPC (s7.pc+32)
    have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
      (show eval forward e.prog 6 s6 = s7 from plusStep _ _ 10 10 9) ⟨rfl,rfl⟩
    have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl
      (show eval forward e.prog 7 s7 = s15 from rfl) ⟨rfl,rfl⟩
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7
    exact ⟨s15,p7.movePc (j := 15) 32 (by decide),rfl,(BitVec.ofNat_add ..).symm,rfl,rfl,
      fun q _ => ha.2.memory q,walked⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    let s8 := s5.setPC (s5.pc+12)
    have p8 : At e s8 8 := p5.movePc 12 (by decide)
    have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl ev ⟨rfl,rfl⟩
    let s9 := (put s8 10 (addr (base m a) + addr 55)).advancePC
    have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
      (show eval forward e.prog 8 s8 = s9 from addImmStep _ _ 10 10 55) ⟨rfl,rfl⟩
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w8
    exact ⟨s9,(p8.write (d := 10) (by decide) _).next,rfl,(BitVec.ofNat_add ..).symm,rfl,rfl,
      fun q _ => ha.2.memory q,walked⟩

end Lantern.Proofs.ARM64.RlpHeader
