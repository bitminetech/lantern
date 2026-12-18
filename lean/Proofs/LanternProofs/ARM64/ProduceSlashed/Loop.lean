import LanternProofs.ARM64.ProduceSlashed.Tests

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

theorem Decided.prepend {t : State} {xs ys : List Event} (w : Prefix e s t xs)
    (tail : Decided e m a t p z rs ys) : Decided e m a s p z rs (xs++ys) := by
  obtain ⟨u,h,c,v⟩ := tail
  exact ⟨u,h,c,w.append v⟩

theorem testOne (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Ready e m a s 11) (c : Core s a p (z::rs)) :
    Decided e m a s p z rs (testEvents e m a p z) := by
  have ne : value s 21 ≠ 0 := by
    rw [c.rem]
    have b := cur.small he
    have := cur.positive
    exact mt (wordEq (n := used (z::rs)) (v := 0) (by omega) (by decide)).mp (by omega)
  let s11 := s
  have h11 := h
  let s12 := s11.advancePC
  have h12 : Ready e m a s12 12 := h11.follow
  have w11 : Prefix e s11 s12 [quiet e 11] := by
    refine stepAt ha.1 h11.live h11.memory.ok.loaded h11.pc (by decide) (show instructions[11]! = .cbz .W64 false (r 21) 92 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩) ?_
    rw [cbz,ite_eq_right ne]
  let s13 := put s12 9 (addr z.kind)
  have h13 : Ready e m a s13 13 := h12.write 9 (addr z.kind) (by decide) (by decide)
  have w12 : Prefix e s12 s13 [rd e 12 p] := by
    have w := loadInput ha he h12 9 20 0 (cur.kind he) (by simp (config := {decide := true}) only [s11, s12, vf, vn, vj, putValue, putOther, c.ptr] <;> first | exact BitVec.add_zero _ | exact wordPlus _ 0) rfl (by decide)
    rw [cur.head.kind] at w
    exact w
  let s14 := flags s13 (addr z.kind) 5
  have h14 : Ready e m a s14 14 := h13.flags (addr z.kind) 5
  have w13 : Prefix e s13 s14 [quiet e 13] := by
    refine stepAt ha.1 h13.live h13.memory.ok.loaded h13.pc (by decide) (show instructions[13]! = cmpK 5 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩) ?_
    rw [cmpImm]
    simp (config := {decide := true}) only [s11, s12, s13, vf, vn, vj, putValue, putOther] <;> rfl
  have c13 := c.follow.scratch 9 (addr z.kind) (by decide)
  have c14 := c13.compare (addr z.kind) 5
  have five : addr z.kind = 5 ↔ z.kind = 5 := wordEq cur.valueBound.1 (by decide)
  unfold testEvents
  by_cases hk : z.kind = 5
  · rw [ite_eq_left hk]
    let s15 := s14.advancePC
    have h15 : Ready e m a s15 15 := h14.follow
    have w14 : Prefix e s14 s15 [quiet e 14] := by
      refine stepAt ha.1 h14.live h14.memory.ok.loaded h14.pc (by decide) (show instructions[14]! = .bCond .NE 24 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩) ?_
      dsimp only [s14];rw [neStep,ite_eq_left (five.mpr hk)]
    have w := (Prefix.append (Prefix.append (Prefix.append w11 w12) w13) w14)
    exact Decided.prepend w (proposer ha he cur hk h15 c14.follow)
  rw [ite_eq_right hk]
  let s20 := s14.setPC (s14.pc+24)
  have h20 : Ready e m a s20 20 := h14.jump 24 (j := 20) (by rfl)
  have w14 : Prefix e s14 s20 [quiet e 14] := by
    refine stepAt ha.1 h14.live h14.memory.ok.loaded h14.pc (by decide) (show instructions[14]! = .bCond .NE 24 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩) ?_
    dsimp only [s14];rw [neStep,ite_eq_right (mt five.mp hk)]
  have w := (Prefix.append (Prefix.append (Prefix.append w11 w12) w13) w14)
  refine Decided.prepend w ?_
  let s21 := flags s20 (addr z.kind) 6
  have h21 : Ready e m a s21 21 := h20.flags (addr z.kind) 6
  have w20 : Prefix e s20 s21 [quiet e 20] := by
    refine stepAt ha.1 h20.live h20.memory.ok.loaded h20.pc (by decide) (show instructions[20]! = cmpK 6 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩) ?_
    rw [cmpImm]
    simp (config := {decide := true}) only [s11, s12, s13, s14, s20, vf, vn, vj, putValue, putOther] <;> rfl
  have c21 := (c14.jump (s14.pc+24)).compare (addr z.kind) 6
  have six : addr z.kind = 6 ↔ z.kind = 6 := wordEq cur.valueBound.1 (by decide)
  by_cases hk' : z.kind = 6
  · rw [ite_eq_left hk']
    let s22 := s21.advancePC
    have h22 : Ready e m a s22 22 := h21.follow
    have w21 : Prefix e s21 s22 [quiet e 21] := by
      refine stepAt ha.1 h21.live h21.memory.ok.loaded h21.pc (by decide) (show instructions[21]! = .bCond .NE 28 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩) ?_
      dsimp only [s21];rw [neStep,ite_eq_left (six.mpr hk')]
    exact Decided.prepend (Prefix.append w20 w21) (attester ha he cur hk' h22 c21.follow)
  rw [ite_eq_right hk']
  let s28 := s21.setPC (s21.pc+28)
  have h28 : Ready e m a s28 28 := h21.jump 28 (j := 28) (by rfl)
  have w21 : Prefix e s21 s28 [quiet e 21] := by
    refine stepAt ha.1 h21.live h21.memory.ok.loaded h21.pc (by decide) (show instructions[21]! = .bCond .NE 28 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩) ?_
    dsimp only [s21];rw [neStep,ite_eq_right (mt six.mp hk')]
  have w' := (Prefix.append w20 w21)
  exact ⟨s28,by simpa [hit,hk,hk'] using h28,c21.jump _,w'⟩

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Record → List Event
  | _, [] => [quiet e 11,quiet e 34,quiet e 35]
  | p,z::rs => testEvents e m a p z ++
      if hit a.key z then [quiet e 36] else advanceEvents e p ++ trace e m a (p+stride z) rs

theorem scan (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p rs)
    (h : Ready e m a s 11) (c : Core s a p rs) :
    ∃ t, Ready e m a t 37 ∧ value t 22 = addr a.out ∧ value t 9 = addr (search a.key rs).toNat ∧
      Prefix e s t (trace e m a p rs) := by
  induction rs generalizing p s with
  | nil =>
    have zero : value s 21 = 0 := c.rem
    let s11 := s
    have h11 := h
    let s34 := s11.setPC (s11.pc+92)
    have h34 : Ready e m a s34 34 := h11.jump 92 (j := 34) (by rfl)
    have w11 : Prefix e s11 s34 [quiet e 11] := by
      refine stepAt ha.1 h11.live h11.memory.ok.loaded h11.pc (by decide) (show instructions[11]! = .cbz .W64 false (r 21) 92 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩) ?_
      rw [cbz,ite_eq_left zero]
    let s35 := put s34 9 (0)
    have h35 : Ready e m a s35 35 := h34.write 9 (0) (by decide) (by decide)
    have w34 : Prefix e s34 s35 [quiet e 34] := by
      refine stepAt ha.1 h34.live h34.memory.ok.loaded h34.pc (by decide) (show instructions[34]! = movz 9 0 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩) ?_
      exact moveZero _ _ _ 0
    let s37 := s35.setPC (s35.pc+8)
    have h37 : Ready e m a s37 37 := h35.jump 8 (j := 37) (by rfl)
    have w35 : Prefix e s35 s37 [quiet e 35] := by
      refine stepAt ha.1 h35.live h35.memory.ok.loaded h35.pc (by decide) (show instructions[35]! = .b 8 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩) ?_
      exact branchStep _ _ _
    have out := ((c.jump (s11.pc+92)).scratch 9 0 (by decide)).out
    exact ⟨s37,h37,out,putValue s34 9 0 (by decide),(Prefix.append (Prefix.append w11 w34) w35)⟩
  | cons z rs ih =>
    obtain ⟨b,hb,cb,w⟩ := testOne ha he cur h c
    rw [trace]
    have eq : search a.key (z::rs) = (hit a.key z || search a.key rs) := by simp [search]
    cases ht : hit a.key z with
    | true =>
      rw [ht,ite_eq_left rfl] at hb
      rw [ite_eq_left rfl,eq,ht,Bool.true_or]
      have step : Prefix e b (put b 9 1) [quiet e 36] :=
        stepAt ha.1 hb.live hb.memory.ok.loaded hb.pc (by decide)
          (show instructions[36]! = movz 9 1 from rfl) rfl rfl
          (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩) (moveZero _ _ _ 1)
      exact ⟨_,hb.write 9 1 (by decide) (by decide),(cb.scratch 9 1 (by decide)).out,
        putValue _ 9 1 (by decide),w.append step⟩
    | false =>
      rw [ht,ite_eq_right (by decide)] at hb
      rw [ite_eq_right (by decide),eq,ht,Bool.false_or]
      obtain ⟨u,hu,cu,w'⟩ := advance ha he cur hb cb
      obtain ⟨t,ht,out,res,walk⟩ := ih cur.next hu cu
      exact ⟨t,ht,out,res,w.append (w'.append walk)⟩

end Lantern.ARM64.ProduceSlashed
