import LanternProofs.ARM64.SeenIndex.Digest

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
def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 27,e.state.sp,[⟨false,addr p,4⟩],none⟩
def probeLog (e : Env) (l : Layout) (h : Lantern.Reference.Address) :=
  [quiet e 26,shortLog e (l.cell (l.slot h).toNat),quiet e 28]

theorem inspectCell (hv : Valid l a) (ha : admitted e m a)
    {s26 : State} (b : Cursor e a l i h s26 26) (c : Installed m l s26.mem.read8 T) :
    ∃ u, Cursor e a l i (l.slot h) u (if T (l.slot h).toNat = 0 then 31 else 29) ∧
      Installed m l u.mem.read8 T ∧ Path e s26 u (probeLog e l h) := by
  have H26 := b.live
  let s27 := (put s26 6 (l.slot h)).advancePC
  have f26 : Fragment e s26 s27 (quiet e 26) := by
    apply one (op := .logicalShift .W64 .AND (r 6) (r 6) (r 1) .LSL 0) ha.1 (op _ ⟨26,by decide⟩) H26.code H26.run H26.pc rfl rfl
    · have eq : e.prog.evalInst (.logicalShift .W64 .AND (r 6) (r 6) (r 1) .LSL 0) s26 =
          (put s26 6 (get s26 6 &&& get s26 1)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg] <;> rfl
      rw [eq,b.ix,b.mask];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩
  have H27 : At e a s27 27 := H26.putNext _ _ (by decide)

  have loc : get s27 2 + (get s27 6 <<< 2) = addr (l.cell (l.slot h).toNat) := by
    rw [slot_eq]
    simp (config := {decide := true}) only [s27,getNext,getPutOther,getPutSame,b.tab]
  have val : (s27.mem.read32 (addr (l.cell (l.slot h).toNat))).toNat = T (l.slot h).toNat :=
    (read32_toNat_eq_u32At _ s26.mem.read8 (fun _ => rfl) _).trans (c.data _ (hv.slotLt h))
  let s28 := (put s27 8 (addr (T (l.slot h).toNat))).advancePC
  have f27 : Fragment e s27 s28 (shortLog e (l.cell (l.slot h).toNat)) := by
    apply one (op := loadCell) ha.1 (op _ ⟨27,by decide⟩) H27.code H27.run H27.pc rfl rfl
    · have rd := canRead4_of_canRead1 s27.mem (addr (l.cell (l.slot h).toNat)) (fun j hj =>
        H27.read _ (hv.cellByte (hv.slotLt h) (by rw [← BitVec.ofNat_add];exact inRange (hv.cellFit (hv.slotLt h)) hj)))
      rw [readCell _ _ (loc.symm ▸ rd),loc]
      unfold s28
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [val]
    · exact Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩
  have H28 : At e a s28 28 := H27.putNext _ _ (by decide)
  let k := if T (l.slot h).toNat = 0 then 31 else 29
  let u := s28.setPC (pcAt e k)
  have f28 : Fragment e s28 u (quiet e 28) := by
    apply one (op := .cbz .W32 false (r 8) 12) ha.1 (op _ ⟨28,by decide⟩) H28.code H28.run H28.pc rfl rfl
    · change (if (get s28 8).setWidth 32 == 0 then s28.setPC (s28.pc+12) else s28.advancePC) = _
      have z : ((get s28 8).setWidth 32 == 0) = decide (T (l.slot h).toNat = 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [getNext,getPutSame _ _ _ (by decide),beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
        have lt := narrow s26.mem.read8 (l.cell (l.slot h).toNat)
        rw [c.data _ (hv.slotLt h)] at lt
        have := lt
        simp [addr,BitVec.toNat_setWidth,Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt (by omega : T (l.slot h).toNat < 2^64)]
      simp only [z,decide_eq_true_eq]
      unfold u k
      split
      · exact congrArg s28.setPC (pcForward H28.pc 12 (by decide))
      · exact congrArg s28.setPC (pcForward H28.pc 4 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩
  refine ⟨u,⟨H28.jump k,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ _ walk => f26 _ _ (f27 _ _ (f28 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [u,s28,s27,regPC,getNext,getPutOther,getPutSame,
    b.tab,b.ptr,b.lim,b.num,b.mul,b.mask]

end Lantern.ARM64.SeenIndex
