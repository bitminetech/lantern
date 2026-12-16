import LanternProofs.ARM64.SeenFindKey.Steps

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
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

def introLog (e : Env) (a : Args) :=
  [quiet e 0,quiet e 1,readLog e 2 (a.key+0),
      readLog e 3 (a.key+24),quiet e 4,readLog e 5 (a.key+16),
      quiet e 6,readLog e 7 (a.key+8),quiet e 8,
      quiet e 9,readLog e 10 (a.seen+88),quiet e 11,
      readLog e 12 (a.seen+80),quiet e 13,readLog e 14 (a.seen+8),
      quiet e 15,quiet e 16]


theorem prepare (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u, Row e m a (start m a) u 17 ∧ Path e e.state u (introLog e a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩


  have seen : get s0 0 = addr a.seen := ha.2.argRegs 0 (by simp [argsList])
  have key : get s0 1 = addr a.key := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have fit := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at fit
  let s1 := (put s0 8 (0xffffffff9e37ffff#64)).advancePC
  have f0 : Fragment e s0 s1 (quiet e 0) := by
    apply one (op := .moveWide .W64 .MOVN (r 8) 0x61c8 16) ha.1 (op _ ⟨0,by decide⟩) H0.code H0.run H0.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 8 (0xffffffff9e3779b1#64)).advancePC
  have f1 : Fragment e s1 s2 (quiet e 1) := by
    apply one (op := .moveWide .W64 .MOVK (r 8) 0x79b1 0) ha.1 (op _ ⟨1,by decide⟩) H1.code H1.run H1.pc rfl rfl
    · have h : get s1 8 = 0xffffffff9e37ffff#64 := by rw [getNext,getPutSame _ _ _ (by decide)]
      change (put s1 8 ((get s1 8 &&& ~~~(0xffff#64 <<< 0)) ||| (0x79b1#64 <<< 0))).advancePC = _
      rw [h]; rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 5 (addr (u64At m (a.key+0)))).advancePC
  have f2 : Fragment e s2 s3 (readLog e 2 (a.key+0)) :=
    loadWord (d := 5) (b := 1) (off := 0) (v := u64At m (a.key+0)) ha.1 H2.code H2.run H2.sp H2.pc (op _ ⟨2,by decide⟩)
      (by rw [show get s2 1 = addr a.key by simp (config := {decide := true}) only [s2,s1,key,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H2.read _
        (Or.inr (cwWithin he.keyFit (off := 0) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 3 (addr (u64At m (a.key+24)))).advancePC
  have f3 : Fragment e s3 s4 (readLog e 3 (a.key+24)) :=
    loadWord (d := 3) (b := 1) (off := 24) (v := u64At m (a.key+24)) ha.1 H3.code H3.run H3.sp H3.pc (op _ ⟨3,by decide⟩)
      (by rw [show get s3 1 = addr a.key by simp (config := {decide := true}) only [s3,s2,s1,key,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H3.read _
        (Or.inr (cwWithin he.keyFit (off := 24) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  let s5 := (put s4 5 (get s4 5 * get s4 8 + get s4 3)).advancePC
  have f4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (op := .dataProc3 .W64 .MADD (r 5) (r 5) (r 8) (r 3)) ha.1 (op _ ⟨4,by decide⟩) H4.code H4.run H4.pc rfl rfl
    · exact maddStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
  have H5 : At e a s5 5 := H4.putNext _ _ (by decide)
  let s6 := (put s5 3 (addr (u64At m (a.key+16)))).advancePC
  have f5 : Fragment e s5 s6 (readLog e 5 (a.key+16)) :=
    loadWord (d := 3) (b := 1) (off := 16) (v := u64At m (a.key+16)) ha.1 H5.code H5.run H5.sp H5.pc (op _ ⟨5,by decide⟩)
      (by rw [show get s5 1 = addr a.key by simp (config := {decide := true}) only [s5,s4,s3,s2,s1,key,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H5.read _
        (Or.inr (cwWithin he.keyFit (off := 16) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H6 : At e a s6 6 := H5.putNext _ _ (by decide)
  let s7 := (put s6 5 (get s6 5 * get s6 8 + get s6 3)).advancePC
  have f6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (op := .dataProc3 .W64 .MADD (r 5) (r 5) (r 8) (r 3)) ha.1 (op _ ⟨6,by decide⟩) H6.code H6.run H6.pc rfl rfl
    · exact maddStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩
  have H7 : At e a s7 7 := H6.putNext _ _ (by decide)
  let s8 := (put s7 3 (addr (u64At m (a.key+8)))).advancePC
  have f7 : Fragment e s7 s8 (readLog e 7 (a.key+8)) :=
    loadWord (d := 3) (b := 1) (off := 8) (v := u64At m (a.key+8)) ha.1 H7.code H7.run H7.sp H7.pc (op _ ⟨7,by decide⟩)
      (by rw [show get s7 1 = addr a.key by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,key,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H7.read _
        (Or.inr (cwWithin he.keyFit (off := 8) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H8 : At e a s8 8 := H7.putNext _ _ (by decide)
  let s9 := (put s8 5 (get s8 5 * get s8 8 + get s8 3)).advancePC
  have f8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (op := .dataProc3 .W64 .MADD (r 5) (r 5) (r 8) (r 3)) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
    · exact maddStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩
  have H9 : At e a s9 9 := H8.putNext _ _ (by decide)
  let s10 := (put s9 5 (get s9 5 ^^^ (get s9 5 >>> 29))).advancePC
  have f9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (op := .logicalShift .W64 .EOR (r 5) (r 5) (r 5) .LSR 29) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
    · exact xorStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩
  have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
  let s11 := (put s10 6 (addr (u64At m (a.seen+88)))).advancePC
  have f10 : Fragment e s10 s11 (readLog e 10 (a.seen+88)) :=
    loadWord (d := 6) (b := 0) (off := 88) (v := u64At m (a.seen+88)) ha.1 H10.code H10.run H10.sp H10.pc (op _ ⟨10,by decide⟩)
      (by rw [show get s10 0 = addr a.seen by simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H10.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 88) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H11 : At e a s11 11 := H10.putNext _ _ (by decide)
  let s12 := (put s11 6 (get s11 6 - addr 1)).advancePC
  have f11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (op := immOp .SUB 6 6 1) ha.1 (op _ ⟨11,by decide⟩) H11.code H11.run H11.pc rfl rfl
    · exact subStep _ _ _ 1 (by decide)
    · exact Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩
  have H12 : At e a s12 12 := H11.putNext _ _ (by decide)
  let s13 := (put s12 7 (addr (u64At m (a.seen+80)))).advancePC
  have f12 : Fragment e s12 s13 (readLog e 12 (a.seen+80)) :=
    loadWord (d := 7) (b := 0) (off := 80) (v := u64At m (a.seen+80)) ha.1 H12.code H12.run H12.sp H12.pc (op _ ⟨12,by decide⟩)
      (by rw [show get s12 0 = addr a.seen by simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H12.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 80) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H13 : At e a s13 13 := H12.putNext _ _ (by decide)
  let s14 := (put s13 7 (get s13 0 + get s13 7)).advancePC
  have f13 : Fragment e s13 s14 (quiet e 13) := by
    apply one (op := regOp .ADD (r 7) (r 0) (r 7)) ha.1 (op _ ⟨13,by decide⟩) H13.code H13.run H13.pc rfl rfl
    · exact addRegStep _ _ 7 0 7
    · exact Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩
  have H14 : At e a s14 14 := H13.putNext _ _ (by decide)
  let s15 := (put s14 8 (addr (u64At m (a.seen+8)))).advancePC
  have f14 : Fragment e s14 s15 (readLog e 14 (a.seen+8)) :=
    loadWord (d := 8) (b := 0) (off := 8) (v := u64At m (a.seen+8)) ha.1 H14.code H14.run H14.sp H14.pc (op _ ⟨14,by decide⟩)
      (by rw [show get s14 0 = addr a.seen by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H14.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 8) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)
  let s16 := (put s15 0 (get s15 0 + get s15 8)).advancePC
  have f15 : Fragment e s15 s16 (quiet e 15) := by
    apply one (op := regOp .ADD (r 0) (r 0) (r 8)) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · exact addRegStep _ _ 0 0 8
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  let s17 := (put s16 0 (get s16 0 - addr 32)).advancePC
  have f16 : Fragment e s16 s17 (quiet e 16) := by
    apply one (op := immOp .SUB 0 0 32) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · exact subStep _ _ _ 32 (by decide)
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  have H17 : At e a s17 17 := H16.putNext _ _ (by decide)
  refine ⟨s17,⟨H17,mem,?_,?_,?_,?_,?_,?_⟩,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ (f12 _ _ (f13 _ _ (f14 _ _ (f15 _ _ (f16 _ _ (walk)))))))))))))))))⟩
  all_goals simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,seen,key,out,start_eq,mix,mask,slots,table,keys,Nat.add_zero,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> simp only [addr,BitVec.ofNat_add] <;> rfl

end Lantern.ARM64.SeenFindKey
