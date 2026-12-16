import LanternProofs.ARM64.PtcVote.Field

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

structure Live (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  node : get s 0 = addr a.node
  ptc : get s 1 = addr a.ptc
  validator : get s 2 = addr (key m a)
  payload : get s 3 = addr (present m a)
  data : get s 4 = addr (available m a)
  yes : get s 5 = addr (record m a)
  ix : get s 6 = addr i
  total : get s 7 = addr n
  out : get s 15 = addr a.out

structure Row (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) (k : Nat)
    : Prop extends Live m a i n s where
  atPC : At e a s k
  done : Progress m a s.mem.read8 i

structure Bits (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) (k : Nat)
    : Prop extends Live m a i n s where
  atPC : At e a s k
  ptr : get s 12 = addr (a.node+i/8)
  value : (get s 11).setWidth 8 = mask i

def Chain (e : Env) (s t : State) (log : List Event) :=
  ∀ f l, DWalk e.prog e.mkEvent 0 t f l → DWalk e.prog e.mkEvent 0 s f (log ++ l)

theorem addrFlag (x : Nat) (b : x < 2^64) : (addr x = 0) ↔ x = 0 := by
  constructor
  · intro eq; have := congrArg BitVec.toNat eq
    simpa [Nat.mod_eq_of_lt b] using this
  · rintro rfl; rfl

theorem choice (x : Nat) (b : x < 2^64) :
    (AddWithCarry64 (addr x) (~~~(addr 0)) true).2.z = decide (x = 0) := by
  rw [subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  rw [show addr 0 = 0#64 from rfl, BitVec.sub_zero]
  exact addrFlag x b

theorem field0 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s19 : State} (h : Bits e m a i n s19 19) :
    ∃ t, Bits e m a i n t 22 ∧ Changed a 0 i true s19.mem.read8 t.mem.read8 ∧
      Chain e s19 t [octetLog e 19 false (loc a 0 i),quiet e 20,octetLog e 21 true (loc a 0 i)] := by
  have H19 := h.atPC
  let x := s19.mem.read8 (addr (loc a 0 i))
  let s20 := (put s19 13 (x.zeroExtend 64)).advancePC
  have f19 := loadFieldByte he ha hi (k := 0) (by decide) H19 (op _ ⟨19,by decide⟩) h.ptr
  have H20 : At e a s20 20 := H19.putNext _ _ (by decide)
  let s21 := (put s20 13 (((get s20 13).setWidth 32 ||| (get s20 11).setWidth 32).zeroExtend 64)).advancePC
  have f20 : Fragment e s20 s21 (quiet e 20) := by
    apply one (op := merge 11) ha.1 (op _ ⟨20,by decide⟩) H20.code H20.run H20.pc rfl rfl
    · exact mergeStep _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)
  have ptr : get s21 12 = addr (a.node+i/8) := by simp (config := {decide := true}) only [s21,s20,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  have val : (get s21 13).setWidth 8 = replace true i x := by
    simp (config := {decide := true}) only [s21,s20,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    simpa using merged x _ h.value
  obtain ⟨f21,ht,hc⟩ := storeField he ha hi (k := 0) (by decide) H21 (op _ ⟨21,by decide⟩) ptr true val
  refine ⟨_,⟨?_,ht,?_,?_⟩,hc,fun f l walk => f19 _ _ (f20 _ _ (f21 _ _ (walk)))⟩
  · constructor <;> simp (config := {decide := true}) only [s21,s20,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s21,s20,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s21,s20,h.value,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

theorem field2 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s22 : State} (h : Bits e m a i n s22 22) :
    ∃ t, Bits e m a i n t 25 ∧ Changed a 2 i true s22.mem.read8 t.mem.read8 ∧
      Chain e s22 t [octetLog e 22 false (loc a 2 i),quiet e 23,octetLog e 24 true (loc a 2 i)] := by
  have H22 := h.atPC
  let x := s22.mem.read8 (addr (loc a 2 i))
  let s23 := (put s22 13 (x.zeroExtend 64)).advancePC
  have f22 := loadFieldByte he ha hi (k := 2) (by decide) H22 (op _ ⟨22,by decide⟩) h.ptr
  have H23 : At e a s23 23 := H22.putNext _ _ (by decide)
  let s24 := (put s23 13 (((get s23 13).setWidth 32 ||| (get s23 11).setWidth 32).zeroExtend 64)).advancePC
  have f23 : Fragment e s23 s24 (quiet e 23) := by
    apply one (op := merge 11) ha.1 (op _ ⟨23,by decide⟩) H23.code H23.run H23.pc rfl rfl
    · exact mergeStep _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩
  have H24 : At e a s24 24 := H23.putNext _ _ (by decide)
  have ptr : get s24 12 = addr (a.node+i/8) := by simp (config := {decide := true}) only [s24,s23,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  have val : (get s24 13).setWidth 8 = replace true i x := by
    simp (config := {decide := true}) only [s24,s23,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    simpa using merged x _ h.value
  obtain ⟨f24,ht,hc⟩ := storeField he ha hi (k := 2) (by decide) H24 (op _ ⟨24,by decide⟩) ptr true val
  refine ⟨_,⟨?_,ht,?_,?_⟩,hc,fun f l walk => f22 _ _ (f23 _ _ (f24 _ _ (walk)))⟩
  · constructor <;> simp (config := {decide := true}) only [s24,s23,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s24,s23,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s24,s23,h.value,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

theorem field1 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s25 : State} (h : Bits e m a i n s25 25) :
    ∃ t, Bits e m a i n t 31 ∧ Changed a 1 i (decide (present m a ≠ 0)) s25.mem.read8 t.mem.read8 ∧
      Chain e s25 t [octetLog e 25 false (loc a 1 i),quiet e 26,quiet e 27,
      quiet e 28,quiet e 29,octetLog e 30 true (loc a 1 i)] := by
  have H25 := h.atPC
  let x := s25.mem.read8 (addr (loc a 1 i))
  let s26 := (put s25 13 (x.zeroExtend 64)).advancePC
  have f25 := loadFieldByte he ha hi (k := 1) (by decide) H25 (op _ ⟨25,by decide⟩) h.ptr
  have H26 : At e a s26 26 := H25.putNext _ _ (by decide)
  let s27 := (put s26 13 (((get s26 13).setWidth 32 &&& ~~~((get s26 11).setWidth 32)).zeroExtend 64)).advancePC
  have f26 : Fragment e s26 s27 (quiet e 26) := by
    apply one (op := clearBit) ha.1 (op _ ⟨26,by decide⟩) H26.code H26.run H26.pc rfl rfl
    · exact clearStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩
  have H27 : At e a s27 27 := H26.putNext _ _ (by decide)
  let s28 := (s27.setPState (AddWithCarry64 (addr (present m a)) (~~~(addr 0)) true).2).advancePC
  have f27 : Fragment e s27 s28 (quiet e 27) := by
    apply one (op := cmpImm 3 0) ha.1 (op _ ⟨27,by decide⟩) H27.code H27.run H27.pc rfl rfl
    · rw [cmpIStep _ _ _ _ (by decide),show get s27 3 = addr (present m a) by simp (config := {decide := true}) only [s27,s26,h.payload,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
    · exact Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩
  have H28 : At e a s28 28 := H27.cmp _ _
  let s29 := (put s28 14 (if (present m a) = 0 then 0 else ((get s25 11).setWidth 32).zeroExtend 64)).advancePC
  have f28 : Fragment e s28 s29 (quiet e 28) := by
    apply one (op := selectMask) ha.1 (op _ ⟨28,by decide⟩) H28.code H28.run H28.pc rfl rfl
    · rw [selectStep,show s28.pstate.z = decide ((present m a) = 0) from choice _ (GetBalanceAfterWithdrawals.u64At_lt _ _),show get s28 11 = get s25 11 by simp (config := {decide := true}) only [s28,s27,s26,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
      simp only [s29,decide_eq_true_eq]
    · exact Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩
  have H29 : At e a s29 29 := H28.putNext _ _ (by decide)
  let s30 := (put s29 13 (((get s29 13).setWidth 32 ||| (get s29 14).setWidth 32).zeroExtend 64)).advancePC
  have f29 : Fragment e s29 s30 (quiet e 29) := by
    apply one (op := merge 14) ha.1 (op _ ⟨29,by decide⟩) H29.code H29.run H29.pc rfl rfl
    · exact mergeStep _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩
  have H30 : At e a s30 30 := H29.putNext _ _ (by decide)
  have ptr : get s30 12 = addr (a.node+i/8) := by simp (config := {decide := true}) only [s30,s29,s28,s27,s26,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  have val : (get s30 13).setWidth 8 = replace (decide (present m a ≠ 0)) i x := by
    simp (config := {decide := true}) only [s30,s29,s28,s27,s26,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    have res := replaced x _ h.value (decide (present m a ≠ 0))
    by_cases isZero : (present m a) = 0 <;> simp [isZero] at res ⊢ <;> exact res
  obtain ⟨f30,ht,hc⟩ := storeField he ha hi (k := 1) (by decide) H30 (op _ ⟨30,by decide⟩) ptr (decide (present m a ≠ 0)) val
  refine ⟨_,⟨?_,ht,?_,?_⟩,hc,fun f l walk => f25 _ _ (f26 _ _ (f27 _ _ (f28 _ _ (f29 _ _ (f30 _ _ (walk))))))⟩
  · constructor <;> simp (config := {decide := true}) only [s30,s29,s28,s27,s26,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s30,s29,s28,s27,s26,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s30,s29,s28,s27,s26,h.value,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

theorem field3 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s31 : State} (h : Bits e m a i n s31 31) :
    ∃ t, Bits e m a i n t 37 ∧ Changed a 3 i (decide (available m a ≠ 0)) s31.mem.read8 t.mem.read8 ∧
      Chain e s31 t [octetLog e 31 false (loc a 3 i),quiet e 32,quiet e 33,
      quiet e 34,quiet e 35,octetLog e 36 true (loc a 3 i)] := by
  have H31 := h.atPC
  let x := s31.mem.read8 (addr (loc a 3 i))
  let s32 := (put s31 13 (x.zeroExtend 64)).advancePC
  have f31 := loadFieldByte he ha hi (k := 3) (by decide) H31 (op _ ⟨31,by decide⟩) h.ptr
  have H32 : At e a s32 32 := H31.putNext _ _ (by decide)
  let s33 := (put s32 13 (((get s32 13).setWidth 32 &&& ~~~((get s32 11).setWidth 32)).zeroExtend 64)).advancePC
  have f32 : Fragment e s32 s33 (quiet e 32) := by
    apply one (op := clearBit) ha.1 (op _ ⟨32,by decide⟩) H32.code H32.run H32.pc rfl rfl
    · exact clearStep _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩
  have H33 : At e a s33 33 := H32.putNext _ _ (by decide)
  let s34 := (s33.setPState (AddWithCarry64 (addr (available m a)) (~~~(addr 0)) true).2).advancePC
  have f33 : Fragment e s33 s34 (quiet e 33) := by
    apply one (op := cmpImm 4 0) ha.1 (op _ ⟨33,by decide⟩) H33.code H33.run H33.pc rfl rfl
    · rw [cmpIStep _ _ _ _ (by decide),show get s33 4 = addr (available m a) by simp (config := {decide := true}) only [s33,s32,h.data,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
    · exact Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩
  have H34 : At e a s34 34 := H33.cmp _ _
  let s35 := (put s34 14 (if (available m a) = 0 then 0 else ((get s31 11).setWidth 32).zeroExtend 64)).advancePC
  have f34 : Fragment e s34 s35 (quiet e 34) := by
    apply one (op := selectMask) ha.1 (op _ ⟨34,by decide⟩) H34.code H34.run H34.pc rfl rfl
    · rw [selectStep,show s34.pstate.z = decide ((available m a) = 0) from choice _ (GetBalanceAfterWithdrawals.u64At_lt _ _),show get s34 11 = get s31 11 by simp (config := {decide := true}) only [s34,s33,s32,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
      simp only [s35,decide_eq_true_eq]
    · exact Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩
  have H35 : At e a s35 35 := H34.putNext _ _ (by decide)
  let s36 := (put s35 13 (((get s35 13).setWidth 32 ||| (get s35 14).setWidth 32).zeroExtend 64)).advancePC
  have f35 : Fragment e s35 s36 (quiet e 35) := by
    apply one (op := merge 14) ha.1 (op _ ⟨35,by decide⟩) H35.code H35.run H35.pc rfl rfl
    · exact mergeStep _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩
  have H36 : At e a s36 36 := H35.putNext _ _ (by decide)
  have ptr : get s36 12 = addr (a.node+i/8) := by simp (config := {decide := true}) only [s36,s35,s34,s33,s32,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  have val : (get s36 13).setWidth 8 = replace (decide (available m a ≠ 0)) i x := by
    simp (config := {decide := true}) only [s36,s35,s34,s33,s32,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    have res := replaced x _ h.value (decide (available m a ≠ 0))
    by_cases isZero : (available m a) = 0 <;> simp [isZero] at res ⊢ <;> exact res
  obtain ⟨f36,ht,hc⟩ := storeField he ha hi (k := 3) (by decide) H36 (op _ ⟨36,by decide⟩) ptr (decide (available m a ≠ 0)) val
  refine ⟨_,⟨?_,ht,?_,?_⟩,hc,fun f l walk => f31 _ _ (f32 _ _ (f33 _ _ (f34 _ _ (f35 _ _ (f36 _ _ (walk))))))⟩
  · constructor <;> simp (config := {decide := true}) only [s36,s35,s34,s33,s32,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s36,s35,s34,s33,s32,h.ptr,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · simp (config := {decide := true}) only [s36,s35,s34,s33,s32,h.value,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

end Lantern.ARM64.PtcVote
