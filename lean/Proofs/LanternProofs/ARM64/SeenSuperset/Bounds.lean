import LanternProofs.ARM64.SeenSuperset.Words

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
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
structure ByteRow (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i j : Nat) (s : State) (k : Nat) : Prop extends Row e m a i s k where
  lim : get s 9 = addr (span a)
  num : get s 10 = addr j

def spanLog (e : Env) (a : Args) := [readLog e 36 (a.selector+24),quiet e 37,quiet e 38,quiet e 39]

theorem prepareSpan (he : Entry m a) (ha : admitted e m a)
    (hi : i < count m a) (hm : Matches m a i) {s36 : State}
    (b : Row e m a i s36 36) :
    ∃ u, ByteRow e m a i 0 u 40 ∧ Path e s36 u (spanLog e a) := by
  have H36 := b.atPC
  let s37 := (put s36 9 (addr (u64At m (a.selector+24)))).advancePC
  have f36 : Fragment e s36 s37 (readLog e 36 (a.selector+24)) :=
    loadWord (d := 9) (b := 1) (off := 24) (v := u64At m (a.selector+24)) ha.1 H36.code H36.run H36.sp H36.pc (op _ ⟨36,by decide⟩)
      (by rw [b.sel,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H36.read _
        (Or.inr (Or.inl (cwWithin he.selFit (off := 24) (by decide) hj)))))
      (by rw [b.mem])
  have H37 : At e a s37 37 := H36.putNext _ _ (by decide)
  let s38 := (put s37 9 (get s37 9 + 7)).advancePC
  have f37 : Fragment e s37 s38 (quiet e 37) := by
    apply one (op := immOp .ADD 9 9 7) ha.1 (op _ ⟨37,by decide⟩) H37.code H37.run H37.pc rfl rfl
    · rw [stepPtr];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩
  have H38 : At e a s38 38 := H37.putNext _ _ (by decide)
  let s39 := (put s38 9 (addr (span a))).advancePC
  have f38 : Fragment e s38 s39 (quiet e 38) := by
    apply one (op := lsr 9 9 3) ha.1 (op _ ⟨38,by decide⟩) H38.code H38.run H38.pc rfl rfl
    · rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s38 9 (get s38 9 >>> (3 : Nat))).advancePC = _
      simp (config := {decide := true}) only [s39,s38,s37,getNext,getPutSame,he.spanEq hi hm]
    · exact Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩
  have H39 : At e a s39 39 := H38.putNext _ _ (by decide)
  let s40 := (put s39 10 (addr 0)).advancePC
  have f39 : Fragment e s39 s40 (quiet e 39) := by
    apply one (op := movZ 10 0) ha.1 (op _ ⟨39,by decide⟩) H39.code H39.run H39.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩
  have H40 : At e a s40 40 := H39.putNext _ _ (by decide)
  refine ⟨s40,⟨⟨H40,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,fun _ _ walk => f36 _ _ (f37 _ _ (f38 _ _ (f39 _ _ walk)))⟩
  all_goals simp (config := {decide := true}) only [s40,s39,s38,s37,getNext,getPutSame,getPutOther,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

theorem testByte (he : Entry m a) (hn : n < count m a) (hm : Matches m a n) (ha : admitted e m a) (hi : i ≤ (span a))
    {s4 : State} (b : ByteRow e m a n i s4 40) :
    ∃ u, ByteRow e m a n i u (if i < (span a) then 42 else 55) ∧
      Path e s4 u [quiet e 40,quiet e 41] := by
  have H4 := b.atPC
  have bound := show span a < 2^64 by have := he.limit hn hm;omega
  let s5 := (s4.setPState (AddWithCarry64 (addr i) (~~~(addr (span a))) true).2).advancePC
  have f4 : Fragment e s4 s5 (quiet e 40) := by
    apply one (op := regOp .SUBS .xzr (r 10) (r 9)) ha.1 (op _ ⟨40,by decide⟩) H4.code H4.run H4.pc rfl rfl
    · rw [cmpStep,b.num,b.lim]
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
  have H5 : At e a s5 41 := H4.cmp _ _
  let dest := if i < (span a) then 42 else 55
  let s6 := s5.setPC (pcAt e dest)
  have f5 : Fragment e s5 s6 (quiet e 41) := by
    apply one (op := .bCond .CS 56) ha.1 (op _ ⟨41,by decide⟩) H5.code H5.run H5.pc rfl rfl
    · change (if (AddWithCarry64 (addr i) (~~~(addr (span a))) true).2.c then s5.setPC (s5.pc+56) else s5.advancePC) = _
      rw [subC]
      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt bound,← Nat.not_lt,ite_not]
      unfold s6 dest
      split
      · exact congrArg s5.setPC (advancePcAt H5.pc)
      · exact congrArg s5.setPC (pcForward H5.pc 56 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
  refine ⟨s6,?_,fun _ _ walk => f4 _ _ (f5 _ _ (walk))⟩
  exact ⟨⟨H5.jump dest,b.mem,b.ptr,b.rem,b.sel,b.root,b.bits,b.out⟩,b.lim,b.num⟩

end Lantern.ARM64.SeenSuperset
