import LanternProofs.ARM64.SeenFindKey.Prepare

namespace Lantern.ARM64.SeenFindKey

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


def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 18,e.state.sp,[⟨false,addr p,4⟩],none⟩
def probeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :=
  [quiet e 17,shortLog e (cell m a h),quiet e 19]

theorem probe (he : Entry .find m a) (ha : admitted e m a)
    {s17 : State} (b : Row e m a h s17 17) :
    ∃ u, Row e m a (slot m a h) u (if pos m a h = 0 then 39 else 20) ∧
      get u 8 = addr (pos m a h) ∧ Path e s17 u (probeLog e m a h) := by
  have H17 := b.atPC
  let s18 := (put s17 5 (slot m a h)).advancePC
  have f17 : Fragment e s17 s18 (quiet e 17) := by
    apply one (op := .logicalShift .W64 .AND (r 5) (r 5) (r 6) .LSL 0) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · have eq : e.prog.evalInst (.logicalShift .W64 .AND (r 5) (r 5) (r 6) .LSL 0) s17 =
          (put s17 5 (get s17 5 &&& get s17 6)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg] <;> rfl
      rw [eq,b.ix,b.mask];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩
  have H18 : At e a s18 18 := H17.putNext _ _ (by decide)

  have loc : get s18 7 + (get s18 5 <<< 2) = addr (cell m a h) := by
    rw [cell_eq]
    simp (config := {decide := true}) only [s18,getNext,getPutOther,getPutSame,b.table]
  have val : (s18.mem.read32 (addr (cell m a h))).toNat = pos m a h :=
    read32_toNat_eq_u32At _ m (fun p => congrFun b.mem p) _
  let s19 := (put s18 8 (addr (pos m a h))).advancePC
  have f18 : Fragment e s18 s19 (shortLog e (cell m a h)) := by
    apply one (op := loadCell) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · have rd := canRead4_of_canRead1 s18.mem (addr (cell m a h)) (fun j hj =>
        H18.read _ (he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)))
      rw [readCell _ _ (loc.symm ▸ rd),loc]
      unfold s19
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [val]
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩
  have H19 : At e a s19 19 := H18.putNext _ _ (by decide)
  let k := if pos m a h = 0 then 39 else 20
  let u := s19.setPC (pcAt e k)
  have f19 : Fragment e s19 u (quiet e 19) := by
    apply one (op := .cbz .W32 false (r 8) 80) ha.1 (op _ ⟨19,by decide⟩) H19.code H19.run H19.pc rfl rfl
    · change (if (get s19 8).setWidth 32 == 0 then s19.setPC (s19.pc+80) else s19.advancePC) = _
      have z : ((get s19 8).setWidth 32 == 0) = decide (pos m a h = 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [getNext,getPutSame _ _ _ (by decide),beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
        have := he.posLt h
        simp [addr,BitVec.toNat_setWidth,Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt (by omega : pos m a h < 2^64)]
      simp only [z,decide_eq_true_eq]
      unfold u k
      split
      · exact congrArg s19.setPC (pcForward H19.pc 80 (by decide))
      · exact congrArg s19.setPC (pcForward H19.pc 4 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩
  refine ⟨u,⟨H19.jump k,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ _ walk => f17 _ _ (f18 _ _ (f19 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [u,s19,s18,regPC,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.out,b.mask,b.table]

end Lantern.ARM64.SeenFindKey
