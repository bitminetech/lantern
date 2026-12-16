import LanternProofs.ARM64.PtcVote.Edits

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


def matchLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  if member m a i = key m a then
    quiet e 12 :: quiet e 13 :: (if record m a = 0 then [] else edits e a i)
  else []

def bodyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 9 (a.ptc+i*8) :: quiet e 10 :: quiet e 11 :: matchLog e m a i ++ [quiet e 37,quiet e 38]

theorem recordVote (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s12 : State} (h : Row e m a i (count m a i) s12 12) (same : member m a i = key m a) :
    ∃ t, At e a t 37 ∧ Live m a i (count m a (i+1)) t ∧ Progress m a t.mem.read8 (i+1) ∧
      Chain e s12 t (matchLog e m a i) := by
  have H12 := h.atPC
  let s13 := (put s12 7 (addr (count m a (i+1)))).advancePC
  have f12 : Fragment e s12 s13 (quiet e 12) := by
    apply one (op := immOp .ADD 7 7 1) ha.1 (op _ ⟨12,by decide⟩) H12.code H12.run H12.pc rfl rfl
    · rw [stepPtr,h.total]
      unfold s13;rw [countStep _ _ hi,ite_eq_left same];unfold addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩
  have H13 : At e a s13 13 := H12.putNext _ _ (by decide)

  let k := if record m a = 0 then 37 else 14
  let u := s13.setPC (pcAt e k)
  have f13 : Fragment e s13 u (quiet e 13) := by
    apply one (op := .cbz .W64 false (r 5) 96) ha.1 (op _ ⟨13,by decide⟩) H13.code H13.run H13.pc rfl rfl
    · have ptr : get s13 5 = addr (record m a) := by
        simp (config := {decide := true}) only [s13,getNext,getPutOther,h.yes]
      change (if get s13 5 == 0 then s13.setPC (s13.pc + 96) else s13.advancePC) = _
      have flag : (get s13 5 == 0) = decide (record m a = 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [ptr,beq_iff_eq,decide_eq_true_eq]
        exact addrFlag _ (GetBalanceAfterWithdrawals.u64At_lt _ _)
      rw [flag]
      unfold u k
      by_cases no : record m a = 0 <;> simp only [decide_eq_true_eq,no,↓reduceIte]
      · exact congrArg s13.setPC (pcForward H13.pc 96 (by decide))
      · exact congrArg s13.setPC (advancePcAt H13.pc)
    · exact Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩
  have row : Row e m a i (count m a (i+1)) u k := by
    refine ⟨?_,H13.jump k,h.done⟩
    constructor <;> simp (config := {decide := true}) only [s13,u,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  unfold k at row
  rw [matchLog,ite_eq_left same]
  by_cases no : record m a = 0
  · rw [ite_eq_left no] at row ⊢
    exact ⟨u,row.atPC,row.toLive,row.done.skip (.inr no),fun _ _ w => f12 _ _ (f13 _ _ w)⟩
  · rw [ite_eq_right no] at row ⊢
    obtain ⟨v,hv,lv,pv,cv⟩ := updateFields he ha hi row same no
    exact ⟨v,hv,lv,pv,fun _ _ w => f12 _ _ (f13 _ _ (cv _ _ w))⟩

theorem compareMember (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s9 : State} (h : Row e m a i (count m a i) s9 9) :
    ∃ t, At e a t 37 ∧ Live m a i (count m a (i+1)) t ∧ Progress m a t.mem.read8 (i+1) ∧
      Chain e s9 t (readLog e 9 (a.ptc+i*8) :: quiet e 10 :: quiet e 11 :: matchLog e m a i) := by
  have H9 := h.atPC
  have ptr : get s9 1 + (get s9 6 <<< 3) = addr (a.ptc+i*8) := by
    rw [h.ptc,h.ix,BitVec.shiftLeft_eq_mul_twoPow]
    unfold addr; rw [BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  have can := canRead8_of_canRead1 s9.mem (addr (a.ptc+i*8)) (fun j hj => H9.read _
      (.inl (.inl (cwWithin he.ptcFit (by omega : i*8+8 ≤ size a * 8) hj))))
  let s10 := (put s9 8 (addr (member m a i))).advancePC
  have f9 : Fragment e s9 s10 (readLog e 9 (a.ptc+i*8)) := by
    apply one (op := memberOp) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
    · have v : s9.mem.read64 (addr (a.ptc+i*8)) = addr (member m a i) := by
        apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show member m a i < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _)]
        exact memberAt he hi (Progress.inputs he h.done)
      rw [readMember _ _ (by rw [ptr];exact can),ptr,v]
    · have ex (x : BitVec 64) : extendVal .W64 x .UXTX 3 = x <<< 3 := by simp [extendVal]
      refine Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,?_,rfl⟩
      change [DataAccess.mk false (get s9 1 + extendVal .W64 (get s9 6) .UXTX 3) 8] = _
      rw [ex,ptr]
  have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
  let s11 := (s10.setPState (AddWithCarry64 (addr (member m a i)) (~~~(addr (key m a))) true).2).advancePC
  have f10 : Fragment e s10 s11 (quiet e 10) := by
    apply one (op := regOp .SUBS .xzr (r 8) (r 2)) ha.1 (op _ ⟨10,by decide⟩) H10.code H10.run H10.pc rfl rfl
    · rw [cmpStep,show get s10 8 = addr (member m a i) by simp (config := {decide := true}) only [s10,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,show get s10 2 = addr (key m a) by simp (config := {decide := true}) only [s10,h.validator,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
    · exact Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩
  have H11 : At e a s11 11 := H10.cmp _ _
  let k := if member m a i = key m a then 12 else 37
  let u := s11.setPC (pcAt e k)
  have f11 : Fragment e s11 u (quiet e 11) := by
    apply one (op := .bCond .NE 104) ha.1 (op _ ⟨11,by decide⟩) H11.code H11.run H11.pc rfl rfl
    · have z : s11.pstate.z = decide (member m a i = key m a) := by
        change (AddWithCarry64 _ _ _).2.z = _
        rw [subZ];apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq,decide_eq_true_eq,show ∀ x y : BitVec 64, x-y=0 ↔ x=y from by intros;bv_omega,
          ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show member m a i < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _),Nat.mod_eq_of_lt (show key m a < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _)]
      change (if !s11.pstate.z then s11.setPC (s11.pc+104) else s11.advancePC) = _
      rw [z]
      unfold u k
      split
      · rename_i neq
        simp at neq
        rw [ite_eq_right neq]
        exact congrArg s11.setPC (pcForward H11.pc 104 (by decide))
      · rename_i eq
        simp at eq
        rw [ite_eq_left eq]
        exact congrArg s11.setPC (advancePcAt H11.pc)
    · exact Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩
  have row : Row e m a i (count m a i) u k := by
    refine ⟨?_,H11.jump k,h.done⟩
    constructor <;> simp (config := {decide := true}) only [s11,s10,u,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  unfold k at row
  by_cases same : member m a i = key m a
  · rw [ite_eq_left same] at row
    obtain ⟨v,hv,lv,pv,cv⟩ := recordVote he ha hi row same
    exact ⟨v,hv,lv,pv,fun _ _ w => f9 _ _ (f10 _ _ (f11 _ _ (cv _ _ w)))⟩
  · rw [ite_eq_right same] at row
    rw [matchLog,ite_eq_right same,countStep _ _ hi,ite_eq_right same,Nat.add_zero]
    exact ⟨u,row.atPC,row.toLive,row.done.skip (.inl same),fun _ _ w => f9 _ _ (f10 _ _ (f11 _ _ w))⟩

end Lantern.ARM64.PtcVote
