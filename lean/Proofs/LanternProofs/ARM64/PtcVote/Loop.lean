import LanternProofs.ARM64.PtcVote.Member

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


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 7,quiet e 8,writeLog e 39 a.out,quiet e 40,quiet e 41]
  | n+1 => quiet e 7 :: quiet e 8 :: (bodyLog e m a i ++ loopLog e m a (i+1) n)

theorem exitRun (he : Entry m a) (ha : admitted e m a)
    (h : Row e m a (size a) (count m a (size a)) s 39) :
    Runs e m a s [writeLog e 39 a.out,quiet e 40,quiet e 41] := by
  have hn := h.atPC
  obtain ⟨first,code,w⟩ := emit ha hn.code hn.run hn.sp 39 (r 7) 15 0 a.out (count m a (size a))
    hn.pc (op _ ⟨39,by decide⟩) (by rw [h.out];exact BitVec.add_zero _) h.total
    (countFits _ _ _) he.outFit hn.write (fun _ hp => .inr hp)
  let t := (s.setMem (s.mem.write64 (addr a.out) (addr (count m a (size a))))).advancePC
  have saved (j : Nat) (lo : 18 ≤ j) (hi : j ≤ 30) : get t j = get e.state j := by
    rw [getNext,memGet,hn.saved j lo hi]
  obtain ⟨f,walk,ok⟩ := finish (c := t) (k := 40) ha hn.run
    (advancePcAt (s := s.setMem _ ) hn.pc) code hn.sp hn.fp saved 0
    (op _ ⟨40,by decide⟩) (op _ ⟨41,by decide⟩) (after he h.done w)
  exact ⟨f,first _ _ walk,ok⟩

theorem body (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (row : Row e m a i (count m a i) s 9) :
    ∃ t, Row e m a (i+1) (count m a (i+1)) t 7 ∧ Chain e s t (bodyLog e m a i) := by
  obtain ⟨s37,H37,h,done,pre⟩ := compareMember he ha hi row
  let s38 := (put s37 6 (addr (i+1))).advancePC
  have f37 : Fragment e s37 s38 (quiet e 37) := by
    apply one (op := immOp .ADD 6 6 1) ha.1 (op _ ⟨37,by decide⟩) H37.code H37.run H37.pc rfl rfl
    · rw [stepPtr,h.ix];unfold s38 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩
  have H38 : At e a s38 38 := H37.putNext _ _ (by decide)

  let t := s38.setPC (pcAt e 7)
  have f38 : Fragment e s38 t (quiet e 38) := by
    apply one (op := .b (-124)) ha.1 (op _ ⟨38,by decide⟩) H38.code H38.run H38.pc rfl rfl
    · exact congrArg s38.setPC (pcForward H38.pc (-124) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩
  refine ⟨t,⟨?_,H38.jump 7,done⟩,?_⟩
  · constructor <;> simp (config := {decide := true}) only [s38,t,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
  · intro f l walk
    simp only [bodyLog,List.append_assoc]
    exact pre _ _ (f37 _ _ (f38 _ _ walk))

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    {s7 : State} (h : Row e m a i (count m a i) s7 7) (eq : i+n = size a) :
    Runs e m a s7 (loopLog e m a i n) := by
  induction n generalizing i s7 <;> (
    have H7 := h.atPC
    have b := sizes a
    let s8 := (s7.setPState (AddWithCarry64 (addr i) (~~~(addr (size a))) true).2).advancePC
    have f7 : Fragment e s7 s8 (quiet e 7) := by
      apply one (op := cmpImm 6 (limit a.preset)) ha.1 (op _ ⟨7,by decide⟩) H7.code H7.run H7.pc rfl rfl
      · rw [cmpIStep _ _ _ _ (by rw [sizeLimit];omega),h.ix,sizeLimit]
      · exact Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩
    have H8 : At e a s8 8 := H7.cmp _ _
    let dest := if i < size a then 9 else 39
    let t := s8.setPC (pcAt e dest)
    have f8 : Fragment e s8 t (quiet e 8) := by
      apply one (op := .bCond .CS 124) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
      · change (if (AddWithCarry64 (addr i) (~~~(addr (size a))) true).2.c then s8.setPC (s8.pc+124) else s8.advancePC) = _
        rw [subC]
        simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : size a < 2^64),← Nat.not_lt,ite_not]
        unfold t dest
        split
        · exact congrArg s8.setPC (advancePcAt H8.pc)
        · exact congrArg s8.setPC (pcForward H8.pc 124 (by decide))
      · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩
    have row : Row e m a i (count m a i) t dest := by
      refine ⟨?_,H8.jump dest,h.done⟩
      constructor <;> simp (config := {decide := true}) only [s8,t,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    rw [loopLog])
  · simp only [Nat.add_zero] at eq
    subst i
    rw [show dest = 39 by simp [dest]] at row
    obtain ⟨f,w,ok⟩ := exitRun he ha row
    exact ⟨f,f7 _ _ (f8 _ _ w),ok⟩
  · have hi : i < size a := by omega
    rw [show dest = 9 by simp [dest,hi]] at row
    obtain ⟨u,hu,pre⟩ := body he ha hi row
    rename_i n ih
    obtain ⟨f,w,ok⟩ := ih (i+1) hu (by omega)
    exact ⟨f,f7 _ _ (f8 _ _ (pre _ _ w)),ok⟩

end Lantern.ARM64.PtcVote
