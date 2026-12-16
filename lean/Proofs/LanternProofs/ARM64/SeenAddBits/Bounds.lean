import LanternProofs.ARM64.SeenAddBits.Copy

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


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (s : State) (k : Nat) : Prop where
  live : At e a s k
  progress : Filled m a s.mem.read8 i
  ptr : get s 7 = addr (dest m a+64)
  num : get s 8 = addr i
  lim : get s 9 = addr (span a)
  bits : get s 3 = addr a.bits

def spanLog (e : Env) := [quiet e 23,quiet e 24,quiet e 25,quiet e 26]

theorem prepareSpan (he : Entry m a) (ha : admitted e m a)
    {s23 : State} (b : Moving e m a s23 23 64) (v : get s23 9 = addr (u64At m (a.selector+24))) :
    ∃ t, Cursor e m a 0 t 27 ∧ Path e s23 t (spanLog e) := by
  have H23 := b.live
  let s24 := (put s23 9 (get s23 9 + 7)).advancePC
  have f23 : Fragment e s23 s24 (quiet e 23) := by
    apply one (op := immOp .ADD 9 9 7) ha.1 (op _ ⟨23,by decide⟩) H23.code H23.run H23.pc rfl rfl
    · rw [stepPtr];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩
  have H24 : At e a s24 24 := H23.putNext _ _ (by decide)
  let s25 := (put s24 9 (addr (span a))).advancePC
  have f24 : Fragment e s24 s25 (quiet e 24) := by
    apply one (op := lsr 9 9 3) ha.1 (op _ ⟨24,by decide⟩) H24.code H24.run H24.pc rfl rfl
    · rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s24 9 (get s24 9 >>> (3 : Nat))).advancePC = _
      simp (config := {decide := true}) only [s25,s24,v,getNext,getPutSame,he.spanEq]
    · exact Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩
  have H25 : At e a s25 25 := H24.putNext _ _ (by decide)
  let s26 := (put s25 7 (addr (dest m a+64))).advancePC
  have f25 : Fragment e s25 s26 (quiet e 25) := by
    apply one (op := immOp .ADD 7 7 64) ha.1 (op _ ⟨25,by decide⟩) H25.code H25.run H25.pc rfl rfl
    · rw [stepPtr]
      unfold s26
      simp (config := {decide := true}) only [s25,s24,getNext,getPutOther,b.ptr,addr,BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩
  have H26 : At e a s26 26 := H25.putNext _ _ (by decide)
  let s27 := (put s26 8 (addr 0)).advancePC
  have f26 : Fragment e s26 s27 (quiet e 26) := by
    apply one (op := movZ 8 0) ha.1 (op _ ⟨26,by decide⟩) H26.code H26.run H26.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩
  have H27 : At e a s27 27 := H26.putNext _ _ (by decide)

  refine ⟨s27,⟨H27,⟨b.copy,by intros;omega⟩,?_,?_,?_,?_⟩,fun _ _ walk => f23 _ _ (f24 _ _ (f25 _ _ (f26 _ _ walk)))⟩
  all_goals simp (config := {decide := true}) only [s27,s26,s25,s24,getNext,getPutSame,getPutOther,b.bits]

theorem clear (ha : admitted e m a) (b : Cursor e m a i s 27) :
    ∃ t, Cursor e m a i t 28 ∧ get t 10 = 0 ∧ Fragment e s t (quiet e 27) := by
  have H27 := b.live
  let s27 := s
  let s28 := (put s27 10 (0)).advancePC
  have f27 : Fragment e s27 s28 (quiet e 27) := by
    apply one (op := .moveWide .W32 .MOVZ (r 10) 0 0) ha.1 (op _ ⟨27,by decide⟩) H27.code H27.run H27.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩
  have H28 : At e a s28 28 := H27.putNext _ _ (by decide)

  refine ⟨s28,⟨H28,b.progress,?_,?_,?_,?_⟩,?_,f27⟩
  all_goals simp (config := {decide := true}) only [s28,s27,getNext,getPutSame,getPutOther,b.ptr,b.num,b.lim,b.bits]
theorem testByte (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    {s4 : State} (b : Cursor e m a i s4 28) (zero : get s4 10 = 0) :
    ∃ u, Cursor e m a i u (if i < (span a) then 30 else 31) ∧
      get u 10 = 0 ∧ Path e s4 u [quiet e 28,quiet e 29] := by
  have H4 := b.live
  have bound := show span a < 2^64 by have := he.limit;unfold span;omega
  let s5 := (s4.setPState (AddWithCarry64 (addr i) (~~~(addr (span a))) true).2).advancePC
  have f4 : Fragment e s4 s5 (quiet e 28) := by
    apply one (op := regOp .SUBS .xzr (r 8) (r 9)) ha.1 (op _ ⟨28,by decide⟩) H4.code H4.run H4.pc rfl rfl
    · rw [cmpStep,b.num,b.lim]
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
  have H5 : At e a s5 29 := H4.cmp _ _
  let dest := if i < (span a) then 30 else 31
  let s6 := s5.setPC (pcAt e dest)
  have f5 : Fragment e s5 s6 (quiet e 29) := by
    apply one (op := .bCond .CS 8) ha.1 (op _ ⟨29,by decide⟩) H5.code H5.run H5.pc rfl rfl
    · change (if (AddWithCarry64 (addr i) (~~~(addr (span a))) true).2.c then s5.setPC (s5.pc+8) else s5.advancePC) = _
      rw [subC]
      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt bound,← Nat.not_lt,ite_not]
      unfold s6 dest
      split
      · exact congrArg s5.setPC (advancePcAt H5.pc)
      · exact congrArg s5.setPC (pcForward H5.pc 8 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
  refine ⟨s6,?_,zero,fun _ _ walk => f4 _ _ (f5 _ _ (walk))⟩
  exact ⟨H5.jump dest,b.progress,b.ptr,b.num,b.lim,b.bits⟩

end Lantern.ARM64.SeenAddBits
