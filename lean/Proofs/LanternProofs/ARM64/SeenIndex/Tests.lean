import LanternProofs.ARM64.SeenIndex.Store

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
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

theorem At.cmp (h : At e a s j) (x y : BitVec 64) :
    At e a (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC (j+1) := by
  refine ⟨advancePcAt (s := s.setPState _) h.pc,h.code,h.run,h.sp,h.fp,?_,h.read,h.write⟩
  intro n l u
  simp only [getNext,getPS,h.saved _ l u]



variable {l : Layout} {T : Index}

structure Clear (e : Env) (a : Args) (l : Layout) (i : Nat) (s : State) (k : Nat) : Prop where
  live : At e a s k
  seen : get s 0 = addr a.seen
  lim : get s 1 = addr l.slots
  tab : get s 2 = addr l.table
  num : get s 3 = addr i

structure Row (e : Env) (a : Args) (l : Layout) (i : Nat) (s : State) (k : Nat) : Prop where
  live : At e a s k
  mask : get s 1 = l.mask
  tab : get s 2 = addr l.table
  ptr : get s 3 = addr (l.row i)
  lim : get s 4 = addr l.count
  num : get s 5 = addr i
  mul : get s 9 = 0xffffffff9e3779b1#64

def indexLog (e : Env) (k p : Nat) : Event := ⟨pcAt e k,e.state.sp,[⟨true,addr p,4⟩],none⟩

theorem test4 (hv : Valid l a) (ha : admitted e m a) (hi : i ≤ l.slots)
    {s4 : State} (b : Clear e a l i s4 4) :
    ∃ u, Clear e a l i u (if i < l.slots then 6 else 9) ∧ u.mem = s4.mem ∧
      Path e s4 u [quiet e 4,quiet e 5] := by
  have H4 := b.live
  have bound := hv.slotsLt
  let s5 := (s4.setPState (AddWithCarry64 (addr i) (~~~(addr l.slots)) true).2).advancePC
  have f4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (op := regOp .SUBS .xzr (r 3) (r 1)) ha.1 (op _ ⟨4,by decide⟩) H4.code H4.run H4.pc rfl rfl
    · rw [cmpStep,b.num,b.lim]
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
  have H5 : At e a s5 5 := H4.cmp _ _
  let dest := if i < l.slots then 6 else 9
  let s6 := s5.setPC (pcAt e dest)
  have f5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (op := .bCond .CS 16) ha.1 (op _ ⟨5,by decide⟩) H5.code H5.run H5.pc rfl rfl
    · change (if (AddWithCarry64 (addr i) (~~~(addr l.slots)) true).2.c then s5.setPC (s5.pc+16) else s5.advancePC) = _
      rw [subC]
      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt bound,← Nat.not_lt,ite_not]
      unfold s6 dest
      split
      · exact congrArg s5.setPC (advancePcAt H5.pc)
      · exact congrArg s5.setPC (pcForward H5.pc 16 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
  refine ⟨s6,?_,rfl,fun _ _ walk => f4 _ _ (f5 _ _ (walk))⟩
  constructor
  · exact H5.jump dest
  all_goals simp (config := {decide := true}) only [s6,s5,b.seen,b.lim,b.tab,b.num,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

theorem test16 (hv : Valid l a) (ha : admitted e m a) (hi : i ≤ l.count)
    {s16 : State} (b : Row e a l i s16 16) :
    ∃ u, Row e a l i u (if i < l.count then 18 else 34) ∧ u.mem = s16.mem ∧
      Path e s16 u [quiet e 16,quiet e 17] := by
  have H16 := b.live
  have bound := hv.count64
  let s17 := (s16.setPState (AddWithCarry64 (addr i) (~~~(addr l.count)) true).2).advancePC
  have f16 : Fragment e s16 s17 (quiet e 16) := by
    apply one (op := regOp .SUBS .xzr (r 5) (r 4)) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · rw [cmpStep,b.num,b.lim]
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  have H17 : At e a s17 17 := H16.cmp _ _
  let dest := if i < l.count then 18 else 34
  let s18 := s17.setPC (pcAt e dest)
  have f17 : Fragment e s17 s18 (quiet e 17) := by
    apply one (op := .bCond .CS 68) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · change (if (AddWithCarry64 (addr i) (~~~(addr l.count)) true).2.c then s17.setPC (s17.pc+68) else s17.advancePC) = _
      rw [subC]
      simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt bound,← Nat.not_lt,ite_not]
      unfold s18 dest
      split
      · exact congrArg s17.setPC (advancePcAt H17.pc)
      · exact congrArg s17.setPC (pcForward H17.pc 68 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩
  refine ⟨s18,?_,rfl,fun _ _ walk => f16 _ _ (f17 _ _ (walk))⟩
  constructor
  · exact H17.jump dest
  all_goals simp (config := {decide := true}) only [s18,s17,b.mask,b.tab,b.ptr,b.lim,b.num,b.mul,getNext,getPutOther,getPutSame,getPS,memGet,regPC]

end Lantern.ARM64.SeenIndex
