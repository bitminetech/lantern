import LanternProofs.ARM64.SeenFindKey.Probe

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


theorem follow (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s20 : State} (b : Row e m a (slot m a h) s20 20) (p : get s20 8 = addr (pos m a h)) :
    ∃ u, Row e m a (slot m a h) u 21 ∧ get u 8 = addr (item m a h) ∧
      Fragment e s20 u (quiet e 20) := by
  have H20 := b.atPC
  let s21 := (put s20 8 (addr (item m a h))).advancePC
  have f20 : Fragment e s20 s21 (quiet e 20) := by
    apply one (op := .addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 5) ha.1 (op _ ⟨20,by decide⟩) H20.code H20.run H20.pc rfl rfl
    · have eq : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 5) s20 =
          (put s20 8 (get s20 0 + (get s20 8 <<< 5))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,
          addWithCarry64_false_res] <;> rfl
      rw [eq,b.keys,p,← item_eq hn]
    · exact Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)

  refine ⟨s21,⟨H21,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,f20⟩
  all_goals simp (config := {decide := true}) only [s21,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.out,b.mask,b.ix,b.table]

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : Lantern.Reference.Address) (i j : Nat) :=
  [readLog e i (a.key+j),readLog e (i+1) (item m a h+j),quiet e (i+2),quiet e (i+3)]

theorem branchWord (ha : admitted e m a) {z : State} (H3 : At e a z (i+3))
    (flag : z.pstate.z = decide (same m a h j))
    (last : Bool) (lastFall : last = true → i+4 = 37) (delta : BitVec 64)
    (br : Enc a.preset (i+3) (.bCond (if last then .EQ else .NE) delta))
    (target : addr (4*(i+3)) + delta = addr (4*(if last then 41 else 37))) :
    Fragment e z (z.setPC (pcAt e (if same m a h j then (if last then 41 else i+4) else 37)))
      (quiet e (i+3)) := by
  let idx := if same m a h j then (if last then 41 else i+4) else 37
  let q := z.setPC (pcAt e idx)
  have d : Fragment e z q (quiet e (i+3)) := by
    apply one (i := i+3) (op := .bCond (if last then .EQ else .NE) delta) ha.1 br H3.code H3.run H3.pc
    · cases last <;> rfl
    · cases last <;> rfl
    · have jump := pcForward H3.pc delta target
      have fall : z.pc + 4 = pcAt e (i+4) := by
        exact pcForward H3.pc (addr 4) (by rw [← BitVec.ofNat_add];congr 1)
      unfold q idx
      cases last
      · change (if !z.pstate.z then z.setPC (z.pc+delta) else z.advancePC) = _
        by_cases hq : same m a h j <;> simp only [flag,hq,decide_true,decide_false,Bool.not_false,
          Bool.not_true,↓reduceIte]
        · exact congrArg z.setPC fall
        · exact congrArg z.setPC jump
      · change (if z.pstate.z then z.setPC (z.pc+delta) else z.advancePC) = _
        rw [lastFall rfl] at fall
        by_cases hq : same m a h j <;> simp only [flag,hq,decide_true,decide_false,↓reduceIte]
        · exact congrArg z.setPC jump
        · exact congrArg z.setPC fall
    · cases last <;> exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  exact d

theorem eqFlag (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (AddWithCarry64 (addr x) (~~~addr y) true).2.z = decide (x = y) := by
  rw [subZ];apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,show ∀ x y : BitVec 64, x-y=0 ↔ x=y from by intros;bv_omega,
    ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

attribute [local irreducible] u64At readLE in
theorem checkWord (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e m a (slot m a h) s i) (p : get s 8 = addr (item m a h))
    (j : Nat) (le : j+8 ≤ 32)
    (ld : Enc a.preset i (loadOff 3 1 (addr j))) (rd : Enc a.preset (i+1) (loadOff 4 8 (addr j)))
    (cmp : Enc a.preset (i+2) (regOp .SUBS .xzr (r 3) (r 4)))
    (last : Bool) (lastFall : last = true → i+4 = 37) (delta : BitVec 64)
    (br : Enc a.preset (i+3) (.bCond (if last then .EQ else .NE) delta))
    (target : addr (4*(i+3)) + delta = addr (4*(if last then 41 else 37))) :
    ∃ u, Row e m a (slot m a h) u
      (if same m a h j then (if last then 41 else i+4) else 37) ∧
      get u 8 = addr (item m a h) ∧ Path e s u (pairLog e m a h i j) := by
  have H := b.atPC
  have fit := he.geom.extentFits
  have hx := he.itemBounds hn
  have hk := he.keyFit
  unfold Fits at fit hk
  obtain ⟨vx,hxv⟩ : ∃ n, u64At m (a.key+j) = n := ⟨_,rfl⟩
  obtain ⟨vy,hyv⟩ : ∃ n, u64At m (item m a h+j) = n := ⟨_,rfl⟩
  let x := addr vx
  let y := addr vy
  let u := (put s 3 x).advancePC
  let w := (put u 4 y).advancePC
  let z := (w.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  have f : Fragment e s u (readLog e i (a.key+j)) :=
    loadWord (i := i) (d := 3) (b := 1) (off := j) (p := a.key+j) (v := vx) ha.1 H.code H.run H.sp H.pc ld
      (by rw [b.query,← BitVec.ofNat_add]) (canRead8_of_canRead1 _ _ (fun _ hj =>
        H.read _ (.inr (cwWithin he.keyFit le hj)))) (by rw [b.mem,hxv])
  have H1 : At e a u (i+1) := H.putNext 3 x (by decide)
  have g : Fragment e u w (readLog e (i+1) (item m a h+j)) :=
    loadWord (i := i+1) (d := 4) (b := 8) (off := j) (p := item m a h+j) (v := vy) ha.1 H1.code H1.run H1.sp H1.pc rd
      (by rw [getNext,getPutOther s 8 3 x (by decide),p,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _ (he.itemByte hn le
        (addr_within_sub (by unfold Fits;omega : Fits (item m a h+j) 8) (by decide : 0+8 ≤ 8) hj))))
      (by change u64At s.mem.read8 _ = _;rw [b.mem,hyv])
  have H2 : At e a w (i+2) := H1.putNext 4 y (by decide)
  have c : Fragment e w z (quiet e (i+2)) := by
    apply one (i := i+2) (op := regOp .SUBS .xzr (r 3) (r 4)) ha.1 cmp H2.code H2.run H2.pc rfl rfl
    · rw [cmpStep,show get w 3 = x by simp (config := {decide := true}) only [w,u,getNext,getPutOther,getPutSame],
        show get w 4 = y by simp (config := {decide := true}) only [w,getNext,getPutSame]]
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a z (i+3) := H2.cmp x y
  have flag : z.pstate.z = decide (same m a h j) := by
    change (AddWithCarry64 (addr vx) (~~~addr vy) true).2.z = _
    rw [← hxv,← hyv]
    exact eqFlag (u64At m (a.key+j)) (u64At m (item m a h+j)) (SeenSize.u64At_lt m (a.key+j)) (SeenSize.u64At_lt m (item m a h+j))
  let idx := if same m a h j then (if last then 41 else i+4) else 37
  let q := z.setPC (pcAt e idx)
  have d := branchWord (h := h) (j := j) (i := i) ha H3 flag last lastFall delta br target
  refine ⟨q,⟨H3.jump idx,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ _ walk => f _ _ (g _ _ (c _ _ (d _ _ walk)))⟩
  all_goals simp (config := {decide := true}) only [u,w,z,q,regPC,getNext,getPutOther,getPutSame,
    getPS,p,b.keys,b.query,b.out,b.mask,b.ix,b.table]

end Lantern.ARM64.SeenFindKey
