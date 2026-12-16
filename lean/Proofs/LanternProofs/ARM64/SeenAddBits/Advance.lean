import LanternProofs.ARM64.SeenAddBits.Store

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

abbrev cmpImm (j n : Nat) : Instr :=
  .addSubImm .W64 .SUBS .xzr (r j) (BitVec.ofNat 12 n) false
theorem cmpIStep (p : Program) (s : State) (j n : Nat) (lt : n < 4096) :
    p.evalInst (cmpImm j n) s =
      (s.setPState (AddWithCarry64 (get s j) (~~~(addr n)) true).2).advancePC := by
  have hh : (BitVec.ofNat 12 n).zeroExtend 64 = addr n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Program.evalInst,cmpImm,execInstWithSvc,evalAddSub,hh,State.writeReg]
  <;> rfl


theorem advance (ha : admitted e m a) (hi : i < 256)
    {s32 : State} (H32 : At e a s32 32) (done : Filled m a s32.mem.read8 (i+1))
    (num : get s32 8 = addr i) (ptr : get s32 7 = addr (dest m a+64))
    (lim : get s32 9 = addr (span a)) (bits : get s32 3 = addr a.bits) :
    ∃ t, Cursor e m a (i+1) t (if i+1 < 256 then 27 else 35) ∧
      Path e s32 t [quiet e 32,quiet e 33,quiet e 34] := by
  let s33 := (put s32 8 (addr (i+1))).advancePC
  have f32 : Fragment e s32 s33 (quiet e 32) := by
    apply one (op := immOp .ADD 8 8 1) ha.1 (op _ ⟨32,by decide⟩) H32.code H32.run H32.pc rfl rfl
    · unfold s33;rw [stepPtr,num];unfold addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩
  have H33 : At e a s33 33 := H32.putNext _ _ (by decide)

  let s34 := (s33.setPState (AddWithCarry64 (addr (i+1)) (~~~(addr 256)) true).2).advancePC
  have f33 : Fragment e s33 s34 (quiet e 33) := by
    apply one (op := cmpImm 8 256) ha.1 (op _ ⟨33,by decide⟩) H33.code H33.run H33.pc rfl rfl
    · rw [cmpIStep _ _ _ _ (by decide),show get s33 8 = addr (i+1) by rw [getNext,getPutSame _ _ _ (by decide)]]
    · exact Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩
  have H34 : At e a s34 34 := H33.cmp _ _
  let k := if i+1 < 256 then 27 else 35
  let t := s34.setPC (pcAt e k)
  have f34 : Fragment e s34 t (quiet e 34) := by
    apply one (op := .bCond .CC (-28)) ha.1 (op _ ⟨34,by decide⟩) H34.code H34.run H34.pc rfl rfl
    · change (if !(AddWithCarry64 (addr (i+1)) (~~~(addr 256)) true).2.c then s34.setPC (s34.pc+(-28)) else s34.advancePC) = _
      rw [subC]
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64),
        Nat.mod_eq_of_lt (by decide : 256 < 2^64),Nat.not_le]
      unfold t k
      split
      · exact congrArg s34.setPC (pcForward H34.pc (-28) (by decide))
      · exact congrArg s34.setPC (advancePcAt H34.pc)
    · exact Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩
  refine ⟨t,⟨H34.jump k,done,?_,?_,?_,?_⟩,fun _ _ walk => f32 _ _ (f33 _ _ (f34 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [t,s34,s33,regPC,getNext,getPS,getPutSame,getPutOther,ptr,lim,bits]

end Lantern.ARM64.SeenAddBits
