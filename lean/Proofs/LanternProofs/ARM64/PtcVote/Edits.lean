import LanternProofs.ARM64.PtcVote.Fields

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n : Nat}
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)


def edits (e : Env) (a : Args) (i : Nat) :=
  [quiet e 14,quiet e 15,quiet e 16,
      quiet e 17,quiet e 18,octetLog e 19 false (loc a 0 i),
      quiet e 20,octetLog e 21 true (loc a 0 i),octetLog e 22 false (loc a 2 i),
      quiet e 23,octetLog e 24 true (loc a 2 i),octetLog e 25 false (loc a 1 i),
      quiet e 26,quiet e 27,quiet e 28,
      quiet e 29,octetLog e 30 true (loc a 1 i),octetLog e 31 false (loc a 3 i),
      quiet e 32,quiet e 33,quiet e 34,
      quiet e 35,octetLog e 36 true (loc a 3 i)]

theorem updateFields (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s14 : State} (h : Row e m a i n s14 14) (same : member m a i = key m a)
    (yes : record m a ≠ 0) :
    ∃ t, At e a t 37 ∧ Live m a i n t ∧ Progress m a t.mem.read8 (i+1) ∧
      Chain e s14 t (edits e a i) := by
  have H14 := h.atPC
  have := sizes a
  have ix : i < 2^64 := by omega
  let s15 := (put s14 9 (addr (i/8))).advancePC
  have f14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (op := lsr 9 6 3) ha.1 (op _ ⟨14,by decide⟩) H14.code H14.run H14.pc rfl rfl
    · rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s14 9 (get s14 6 >>> (3 : Nat))).advancePC = _
      rw [h.ix,octetIndex ix]
    · exact Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)
  let s16 := (put s15 10 (addr (i%8))).advancePC
  have f15 : Fragment e s15 s16 (quiet e 15) := by
    apply one (op := .logicalImm .W64 .AND (r 10) (r 6) 7) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · change (put s15 10 (get s15 6 &&& 7)).advancePC = _
      rw [show get s15 6 = addr i by simp (config := {decide := true}) only [s15,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,bitIndex ix]
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  let s17 := (put s16 11 (1#64)).advancePC
  have f16 : Fragment e s16 s17 (quiet e 16) := by
    apply one (op := movZ 11 1) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · exact movZStep _ _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  have H17 : At e a s17 17 := H16.putNext _ _ (by decide)
  let s18 := (put s17 11 (1#64 <<< (i%8))).advancePC
  have f17 : Fragment e s17 s18 (quiet e 17) := by
    apply one (op := .dataProc2 .W64 .LSLV (r 11) (r 11) (r 10)) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · change (put s17 11 (get s17 11 <<< ((get s17 10).toNat % 64))).advancePC = _
      rw [show get s17 11 = 1#64 by simp (config := {decide := true}) only [s17,s16,s15,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,show get s17 10 = addr (i%8) by simp (config := {decide := true}) only [s17,s16,s15,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i%8 < 2^64),Nat.mod_eq_of_lt (by omega : i%8 < 64)]
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩
  have H18 : At e a s18 18 := H17.putNext _ _ (by decide)
  let s19 := (put s18 12 (addr (a.node+i/8))).advancePC
  have f18 : Fragment e s18 s19 (quiet e 18) := by
    apply one (op := regOp .ADD (r 12) (r 0) (r 9)) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · rw [addRegStep,show get s18 0 = addr a.node by simp (config := {decide := true}) only [s18,s17,s16,s15,h.node,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,show get s18 9 = addr (i/8) by simp (config := {decide := true}) only [s18,s17,s16,s15,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩
  have H19 : At e a s19 19 := H18.putNext _ _ (by decide)
  have h19 : Bits e m a i n s19 19 := by
    refine ⟨?_,H19,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) only [s19,s18,s17,s16,s15,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · simp (config := {decide := true}) only [s19,s18,s17,s16,s15,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · simp (config := {decide := true}) only [s19,s18,s17,s16,s15,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
      simp [mask]
  obtain ⟨s22,h22,w0,c0⟩ := field0 he ha hi h19
  obtain ⟨s25,h25,w2,c2⟩ := field2 he ha hi h22
  obtain ⟨s31,h31,w1,c1⟩ := field1 he ha hi h25
  obtain ⟨s37,h37,w3,c3⟩ := field3 he ha hi h31
  refine ⟨s37,h37.atPC,h37.toLive,Progress.applyVote he h.done hi same yes w0 w2 w1 w3,?_⟩
  intro f l walk
  exact f14 _ _ (f15 _ _ (f16 _ _ (f17 _ _ (f18 _ _ (c0 _ _ (c2 _ _ (c1 _ _ (c3 _ _ walk))))))))

end Lantern.ARM64.PtcVote
