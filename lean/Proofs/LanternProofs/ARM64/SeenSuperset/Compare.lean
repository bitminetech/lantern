import LanternProofs.ARM64.SeenSuperset.Prepare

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


def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i j p : Nat) :=
  [readLog e i (row m a n+j),readLog e (i+1) p,quiet e (i+2),quiet e (i+3)]

theorem eqFlag (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (AddWithCarry64 (addr x) (~~~addr y) true).2.z = decide (x = y) := by
  rw [subZ];apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,show ∀ x y : BitVec 64, x-y=0 ↔ x=y from by intros;bv_omega,
    ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]


attribute [local irreducible] u64At readLE in
theorem checkWord (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e m a n s i)
    (j : Nat) (le : j+8 ≤ 320) (reg p off : Nat) (ok : BitVec.ofNat 5 reg ≠ BitVec.ofNat 5 10)
    (qv : get s reg = addr p) (fit : Fits p 32) (lim : off+8 ≤ 32)
    (allow : ∀ q, Within p 32 q → Readable a q)
    (ld : Enc a.preset i (loadOff 10 7 (addr j))) (rd : Enc a.preset (i+1) (loadOff 11 reg (addr off)))
    (cmp : Enc a.preset (i+2) (regOp .SUBS .xzr (r 10) (r 11)))
    (delta : BitVec 64) (br : Enc a.preset (i+3) (.bCond .NE delta))
    (target : addr (4*(i+3)) + delta = addr (4*49)) :
    ∃ u, Row e m a n u (if same m a n j (p+off) then i+4 else 49) ∧
      Path e s u (pairLog e m a n i j (p+off)) := by
  have H := b.atPC
  have hx := he.rowBounds hn
  obtain ⟨vx,hxv⟩ : ∃ x, u64At m (row m a n+j) = x := ⟨_,rfl⟩
  obtain ⟨vy,hyv⟩ : ∃ x, u64At m (p+off) = x := ⟨_,rfl⟩
  let x := addr vx
  let y := addr vy
  let u := (put s 10 x).advancePC
  let w := (put u 11 y).advancePC
  let z := (w.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  have f : Fragment e s u (readLog e i (row m a n+j)) :=
    loadWord (i := i) (d := 10) (b := 7) (off := j) (p := row m a n+j) (v := vx) ha.1 H.code H.run H.sp H.pc ld
      (by rw [b.ptr,← BitVec.ofNat_add]) (canRead8_of_canRead1 _ _ (fun _ hj => H.read _ (he.rowByte hn le
        (addr_within_sub (by unfold Fits;omega : Fits (row m a n+j) 8) (by decide : 0+8 ≤ 8) hj)))) (by rw [b.mem,hxv])
  have H1 : At e a u (i+1) := H.putNext 10 x (by decide)
  have g : Fragment e u w (readLog e (i+1) (p+off)) :=
    loadWord (i := i+1) (d := 11) (b := reg) (off := off) (p := p+off) (v := vy) ha.1 H1.code H1.run H1.sp H1.pc rd
      (by rw [getNext,getPutOther s reg 10 x ok,qv,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _ (allow _ (cwWithin fit lim hj))))
      (by change u64At s.mem.read8 _ = _;rw [b.mem,hyv])
  have H2 : At e a w (i+2) := H1.putNext 11 y (by decide)
  have c : Fragment e w z (quiet e (i+2)) := by
    apply one (i := i+2) (op := regOp .SUBS .xzr (r 10) (r 11)) ha.1 cmp H2.code H2.run H2.pc rfl rfl
    · rw [cmpStep,show get w 10 = x by simp (config := {decide := true}) only [w,u,getNext,getPutOther,getPutSame],
        show get w 11 = y by simp (config := {decide := true}) only [w,getNext,getPutSame]]
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a z (i+3) := H2.cmp x y
  have flag : z.pstate.z = decide (same m a n j (p+off)) := by
    change (AddWithCarry64 (addr vx) (~~~addr vy) true).2.z = _
    rw [← hxv,← hyv]
    exact eqFlag (u64At m (row m a n+j)) (u64At m (p+off)) (SeenSize.u64At_lt m (row m a n+j)) (SeenSize.u64At_lt m (p+off))

  let idx := if same m a n j (p+off) then i+4 else 49
  let q := z.setPC (pcAt e idx)
  have d : Fragment e z q (quiet e (i+3)) := by
    apply one (i := i+3) (op := .bCond .NE delta) ha.1 br H3.code H3.run H3.pc rfl rfl
    · have jump := pcForward H3.pc delta target
      have fall : z.pc + 4 = pcAt e (i+4) := by
        exact pcForward H3.pc (addr 4) (by rw [← BitVec.ofNat_add];congr 1)
      unfold q idx
      change (if !z.pstate.z then z.setPC (z.pc+delta) else z.advancePC) = _
      by_cases hq : same m a n j (p+off) <;> simp only [flag,hq,decide_true,decide_false,Bool.not_false,
        Bool.not_true,↓reduceIte]
      · exact congrArg z.setPC fall
      · exact congrArg z.setPC jump
    · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  refine ⟨q,⟨H3.jump idx,b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ _ walk => f _ _ (g _ _ (c _ _ (d _ _ walk)))⟩
  all_goals simp (config := {decide := true}) only [u,w,z,q,regPC,getNext,getPutOther,getPutSame,
    getPS,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

end Lantern.ARM64.SeenSuperset
