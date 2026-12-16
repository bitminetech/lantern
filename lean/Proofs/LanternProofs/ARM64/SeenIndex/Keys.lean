import LanternProofs.ARM64.SeenIndex.Clear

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


variable {l : Layout} {T : Index}

def keysLog (e : Env) (a : Args) :=
  [quiet e 9,readLog e 10 (a.seen+8),readLog e 11 (a.seen+16),quiet e 12,quiet e 13,quiet e 14,quiet e 15]

theorem beginKeys (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    {s9 : State} (b : Clear e a l l.slots s9 9) (c : Installed m l s9.mem.read8 empty) :
    ∃ t, Row e a l 0 t 16 ∧ Installed m l t.mem.read8 empty ∧ Path e s9 t (keysLog e a) := by
  have H9 := b.live
  have seen := b.seen
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have hv : Valid l a := eq.symm ▸ he.valid
  let s10 := (put s9 1 (get s9 1 - addr 1)).advancePC
  have f9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (op := immOp .SUB 1 1 1) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
    · exact subStep _ _ _ 1 (by decide)
    · exact Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩
  have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
  let s11 := (put s10 3 (addr (u64At m (a.seen+8)))).advancePC
  have f10 : Fragment e s10 s11 (readLog e 10 (a.seen+8)) :=
    loadWord (d := 3) (b := 0) (off := 8) (v := u64At m (a.seen+8)) ha.1 H10.code H10.run H10.sp H10.pc (op _ ⟨10,by decide⟩)
      (by rw [show get s10 0 = addr a.seen by simp (config := {decide := true}) only [s10,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H10.read _ (cwWithin he.geom.extentFits (off := 8) (by omega) hj)))
      (c.keep.head hv (i := 8) (by decide))
  have H11 : At e a s11 11 := H10.putNext _ _ (by decide)
  let s12 := (put s11 4 (addr (u64At m (a.seen+16)))).advancePC
  have f11 : Fragment e s11 s12 (readLog e 11 (a.seen+16)) :=
    loadWord (d := 4) (b := 0) (off := 16) (v := u64At m (a.seen+16)) ha.1 H11.code H11.run H11.sp H11.pc (op _ ⟨11,by decide⟩)
      (by rw [show get s11 0 = addr a.seen by simp (config := {decide := true}) only [s11,s10,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H11.read _ (cwWithin he.geom.extentFits (off := 16) (by omega) hj)))
      (c.keep.head hv (i := 16) (by decide))
  have H12 : At e a s12 12 := H11.putNext _ _ (by decide)
  let s13 := (put s12 3 (get s12 0 + get s12 3)).advancePC
  have f12 : Fragment e s12 s13 (quiet e 12) := by
    apply one (op := regOp .ADD (r 3) (r 0) (r 3)) ha.1 (op _ ⟨12,by decide⟩) H12.code H12.run H12.pc rfl rfl
    · exact addRegStep _ _ 3 0 3
    · exact Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩
  have H13 : At e a s13 13 := H12.putNext _ _ (by decide)
  let s14 := (put s13 9 (0xffffffff9e37ffff#64)).advancePC
  have f13 : Fragment e s13 s14 (quiet e 13) := by
    apply one (op := .moveWide .W64 .MOVN (r 9) 0x61c8 16) ha.1 (op _ ⟨13,by decide⟩) H13.code H13.run H13.pc rfl rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩
  have H14 : At e a s14 14 := H13.putNext _ _ (by decide)
  let s15 := (put s14 9 (0xffffffff9e3779b1#64)).advancePC
  have f14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (op := .moveWide .W64 .MOVK (r 9) 0x79b1 0) ha.1 (op _ ⟨14,by decide⟩) H14.code H14.run H14.pc rfl rfl
    · have h : get s14 9 = 0xffffffff9e37ffff#64 := by rw [getNext,getPutSame _ _ _ (by decide)]
      change (put s14 9 ((get s14 9 &&& ~~~(0xffff#64 <<< 0)) ||| (0x79b1#64 <<< 0))).advancePC = _
      rw [h]; rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)
  let s16 := (put s15 5 (0)).advancePC
  have f15 : Fragment e s15 s16 (quiet e 15) := by
    apply one (op := movZ 5 0) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · exact movZStep _ _ 5 0
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  refine ⟨s16,⟨H16,?_,?_,?_,?_,?_,?_⟩,c,fun _ _ walk => f9 _ _ (f10 _ _ (f11 _ _ (f12 _ _ (f13 _ _ (f14 _ _ (f15 _ _ (walk)))))))⟩
  all_goals simp (config := {decide := true}) only [s16,s15,s14,s13,s12,s11,s10,b.lim,b.tab,seen,Layout.mask,Layout.row,Nat.zero_mul,Nat.add_zero,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;>
    simp only [eq,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base,addr,BitVec.ofNat_add] <;> rfl

end Lantern.ARM64.SeenIndex
