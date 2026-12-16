import LanternProofs.ARM64.SeenAddKey.Prepare

namespace Lantern.ARM64.SeenAddKey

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

theorem At.cmp (h : At e a s j) (x y : BitVec 64) :
    At e a (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC (j+1) := by
  refine ⟨advancePcAt (s := s.setPState _) h.pc,h.code,h.run,h.sp,h.fp,?_,h.read,h.write⟩
  intro n l u
  simp only [getNext,getPS,h.saved _ l u]


def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 15,e.state.sp,[⟨false,addr p,4⟩],none⟩
def probeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :=
  [quiet e 14,shortLog e (cell m a h),quiet e 16]

theorem probe (he : Entry .add m a) (ha : admitted e m a)
    {s14 : State} (b : Row e m a h s14 14) :
    ∃ u, Row e m a (slot m a h) u (if pos m a h = 0 then 19 else 17) ∧
      get u 8 = addr (pos m a h) ∧ Path e s14 u (probeLog e m a h) := by
  have H14 := b.atPC
  let s15 := (put s14 5 (slot m a h)).advancePC
  have f14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (op := .logicalShift .W64 .AND (r 5) (r 5) (r 6) .LSL 0) ha.1 (op _ ⟨14,by decide⟩) H14.code H14.run H14.pc rfl rfl
    · have eq : e.prog.evalInst (.logicalShift .W64 .AND (r 5) (r 5) (r 6) .LSL 0) s14 =
          (put s14 5 (get s14 5 &&& get s14 6)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg] <;> rfl
      rw [eq,b.ix,b.mask];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)

  have loc : get s15 7 + (get s15 5 <<< 2) = addr (cell m a h) := by
    rw [cell_eq]
    simp (config := {decide := true}) only [s15,getNext,getPutOther,getPutSame,b.table]
  have val : (s15.mem.read32 (addr (cell m a h))).toNat = pos m a h :=
    read32_toNat_eq_u32At _ m (fun p => congrFun b.mem p) _
  let s16 := (put s15 8 (addr (pos m a h))).advancePC
  have f15 : Fragment e s15 s16 (shortLog e (cell m a h)) := by
    apply one (op := loadCell) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · have rd := canRead4_of_canRead1 s15.mem (addr (cell m a h)) (fun j hj =>
        H15.read _ (he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)))
      rw [readCell _ _ (loc.symm ▸ rd),loc]
      unfold s16
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [val]
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  let k := if pos m a h = 0 then 19 else 17
  let u := s16.setPC (pcAt e k)
  have f16 : Fragment e s16 u (quiet e 16) := by
    apply one (op := .cbz .W32 false (r 8) 12) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · change (if (get s16 8).setWidth 32 == 0 then s16.setPC (s16.pc+12) else s16.advancePC) = _
      have z : ((get s16 8).setWidth 32 == 0) = decide (pos m a h = 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [getNext,getPutSame _ _ _ (by decide),beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
        have := he.posLt h
        simp [addr,BitVec.toNat_setWidth,Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt (by omega : pos m a h < 2^64)]
      simp only [z,decide_eq_true_eq]
      unfold u k
      split
      · exact congrArg s16.setPC (pcForward H16.pc 12 (by decide))
      · exact congrArg s16.setPC (pcForward H16.pc 4 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  refine ⟨u,⟨H16.jump k,b.mem,?_,?_,?_,?_,?_⟩,?_,fun _ _ walk => f14 _ _ (f15 _ _ (f16 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [u,s16,s15,regPC,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.mask,b.table]

end Lantern.ARM64.SeenAddKey
